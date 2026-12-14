/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.TermSymbolMembership

/-!
# First-order theory purification

A symbol owner partitions the arity-tagged function and relation symbols of a Mathlib first-order
language into disjoint signatures; equality is logical and has no owner. `purify` takes a finite
conjunction of signed atoms and returns one list of literals per component. It replaces alien
arguments and subterms with fresh variables and positive defining equations. Fresh variables are
addresses in the input syntax and belong to a separate summand from the input variables.

For an equation with two nonvariable sides, the procedure uses a shared fresh variable equated to
both sides. For a disequation with two nonvariable sides, it instead names the sides separately
and retains the disequality between their names. Neither step requires a decision procedure for
the component theories.

`purify_pure` proves separation, and `realize_purify_iff` proves equivalence after existentially
projecting away the fresh variables in a fixed structure. `purify_separate_form` combines them
with the resulting equisatisfiability of a conjunction and its separate form. This is the
purification step, not the Nelson–Oppen theory combination procedure.

## Reference

* [C. Tinelli and M. Harandi, *A new correctness proof of the Nelson–Oppen combination
  procedure* (§2, pp. 3–5, especially Proposition 2.1)][tinelli1996nelsonoppen].
-/

public section

namespace Cslib.AutomatedReasoning.TheoryPurification

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Cslib.Logic.FOL (termSymbols formulaSymbols)

variable {L : Language} {α β ι M : Type*}

/-- A signed atomic formula: an equality or a relation application, with `true` for positive
polarity and `false` for negation. A list of literals represents their conjunction. -/
inductive Literal (L : Language) (α : Type*) where
  | equal (positive : Bool) (left right : L.Term α)
  | rel (positive : Bool) {n : ℕ} (R : L.Relations n) (args : Fin n → L.Term α)

/-- Interpret a signed atom as a Mathlib first-order formula with no bound variables. -/
@[expose] def Literal.toFormula : Literal L α → L.Formula α
  | .equal sign t u => if sign then t.equal u else (t.equal u).not
  | .rel sign R ts => if sign then R.formula ts else (R.formula ts).not

@[simp] private theorem realize_equal [L.Structure M] (v : α → M) (b : Bool) (t u : L.Term α) :
    (Literal.equal b t u).toFormula.Realize v ↔
      if b then t.realize v = u.realize v else t.realize v ≠ u.realize v := by
  cases b <;> simp [Literal.toFormula]

@[simp] private theorem realize_rel [L.Structure M] (v : α → M) (b : Bool) {n : ℕ}
    (R : L.Relations n) (ts : Fin n → L.Term α) :
    (Literal.rel b R ts).toFormula.Realize v ↔
      if b then RelMap R (fun i ↦ (ts i).realize v) else ¬RelMap R (fun i ↦ (ts i).realize v) := by
  cases b <;> simp [Literal.toFormula]

private abbrev Fresh (α : Type*) := α ⊕ List ℕ
private abbrev Tagged (L : Language) (α ι : Type*) := ι × Literal L (Fresh α)

private def fresh (p : List ℕ) : L.Term (Fresh α) := .var (Sum.inr p)

private def funOwner (owner : L.Symbols → ι) {n : ℕ} (f : L.Functions n) : ι :=
  owner (Sum.inl ⟨n, f⟩)

private def relOwner (owner : L.Symbols → ι) {n : ℕ} (R : L.Relations n) : ι :=
  owner (Sum.inr ⟨n, R⟩)

private def topOwner (owner : L.Symbols → ι) (fallback : ι) : L.Term α → ι
  | .var _ => fallback
  | .func f _ => funOwner owner f

private def isVariable : L.Term α → Bool
  | .var _ => true
  | .func _ _ => false

/-- Concatenate lists indexed by the arguments of an application (or by the input literals). -/
private def gather {n : ℕ} (f : Fin n → List β) : List β := (List.ofFn f).flatten

@[simp] private theorem mem_gather {n : ℕ} {f : Fin n → List β} {x : β} :
    x ∈ gather f ↔ ∃ i, x ∈ f i := by
  simp [gather]

private def purifyTerm [DecidableEq ι] (owner : L.Symbols → ι) (i : ι) (p : List ℕ)
    (t : L.Term α) : L.Term (Fresh α) × List (Tagged L α ι) :=
  match t with
  | .var x => (.var (Sum.inl x), [])
  | .func f ts =>
    let j := funOwner owner f
    let args := fun a ↦ purifyTerm owner j (p ++ [a.val]) (ts a)
    let u := Term.func f fun a ↦ (args a).1
    let eqs := gather fun a ↦ (args a).2
    if j = i then (u, eqs) else (fresh p, (j, .equal true (fresh p) u) :: eqs)
termination_by structural t

private def purifyLiteral [DecidableEq ι] (owner : L.Symbols → ι) (fallback : ι)
    (p : List ℕ) : Literal L α → List (Tagged L α ι)
  | .rel b R ts =>
    let j := relOwner owner R
    let args := fun a ↦ purifyTerm owner j (p ++ [a.val]) (ts a)
    (j, .rel b R (fun a ↦ (args a).1)) :: gather (fun a ↦ (args a).2)
  | .equal b t u =>
    let i := topOwner owner fallback t
    let j := topOwner owner fallback u
    let pt := p ++ [0]
    let pu := p ++ [1]
    let (t', et) := purifyTerm owner i pt t
    let (u', eu) := purifyTerm owner j pu u
    let main := if isVariable t then [(j, .equal b t' u')]
      else if isVariable u then [(i, .equal b t' u')]
      else if b then [(i, .equal true (fresh pt) t'), (j, .equal true (fresh pt) u')]
      else [(i, .equal true (fresh pt) t'), (j, .equal true (fresh pu) u'),
        (fallback, .equal false (fresh pt) (fresh pu))]
    main ++ et ++ eu

private def taggedPurify [DecidableEq ι] (owner : L.Symbols → ι) (fallback : ι)
    (φ : List (Literal L α)) : List (Tagged L α ι) :=
  gather fun k : Fin φ.length ↦ purifyLiteral owner fallback [k.val] (φ.get k)

/-- Purify a conjunction of literals over disjoint component signatures, giving one pure block
per component. `owner` assigns each function or relation symbol to exactly one component;
`fallback` provides a block for literals with no nonlogical symbols. Original variables are
injected by `Sum.inl` and a fresh name is `Sum.inr` of the address of an input occurrence. -/
def purify [DecidableEq ι] (owner : L.Symbols → ι) (fallback : ι) (φ : List (Literal L α))
    (i : ι) : List (Literal L (α ⊕ List ℕ)) :=
  ((taggedPurify owner fallback φ).filter fun x ↦ x.1 == i).map Prod.snd

private def TermPure (owner : L.Symbols → ι) (i : ι) (t : L.Term β) : Prop :=
  ∀ s ∈ termSymbols (t.relabel (Sum.inl : β → β ⊕ Fin 0)), owner s = i

private def LitPure (owner : L.Symbols → ι) (i : ι) (l : Literal L β) : Prop :=
  ∀ s ∈ formulaSymbols l.toFormula, owner s = i

@[simp] private theorem pure_var (owner : L.Symbols → ι) (i : ι) (x : β) :
    TermPure owner i (.var x) := by
  simp [TermPure]

@[simp] private theorem pure_fresh (owner : L.Symbols → ι) (i : ι) (p : List ℕ) :
    TermPure owner i (fresh p : L.Term (Fresh α)) := pure_var _ _ _

private theorem pure_func (owner : L.Symbols → ι) {n : ℕ} (f : L.Functions n)
    {ts : Fin n → L.Term β} (h : ∀ a, TermPure owner (funOwner owner f) (ts a)) :
    TermPure owner (funOwner owner f) (.func f ts) := by
  intro s hs
  simp only [Term.relabel, Cslib.Logic.FOL.mem_termSymbols_func_iff] at hs
  rcases hs with rfl | ⟨a, ha⟩
  · rfl
  · exact h a s ha

private theorem pure_equal (owner : L.Symbols → ι) {i : ι} (b : Bool) {t u : L.Term β}
    (ht : TermPure owner i t) (hu : TermPure owner i u) :
    LitPure owner i (.equal b t u) := by
  intro s hs
  have h : s ∈ termSymbols (t.relabel (Sum.inl : β → β ⊕ Fin 0)) ∨
      s ∈ termSymbols (u.relabel (Sum.inl : β → β ⊕ Fin 0)) := by
    cases b <;>
      simpa [Literal.toFormula, Term.equal, Term.bdEqual, BoundedFormula.not,
        formulaSymbols] using hs
  exact h.elim (ht s) (hu s)

private theorem pure_rel (owner : L.Symbols → ι) (b : Bool) {n : ℕ} (R : L.Relations n)
    {ts : Fin n → L.Term β} (ht : ∀ a, TermPure owner (relOwner owner R) (ts a)) :
    LitPure owner (relOwner owner R) (.rel b R ts) := by
  intro s hs
  have h : s = Sum.inr ⟨n, R⟩ ∨ ∃ a,
      s ∈ termSymbols ((ts a).relabel (Sum.inl : β → β ⊕ Fin 0)) := by
    cases b <;>
      simpa [Literal.toFormula, Relations.formula, Relations.boundedFormula,
        BoundedFormula.not, formulaSymbols] using hs
  rcases h with rfl | ⟨a, ha⟩
  · rfl
  · exact ht a s ha

private def AllPure (owner : L.Symbols → ι) (ls : List (Tagged L α ι)) : Prop :=
  ∀ x ∈ ls, LitPure owner x.1 x.2

@[simp] private theorem allPure_nil (owner : L.Symbols → ι) :
    AllPure (α := α) owner [] := by simp [AllPure]

@[simp] private theorem allPure_cons (owner : L.Symbols → ι) (x : Tagged L α ι) (xs) :
    AllPure owner (x :: xs) ↔ LitPure owner x.1 x.2 ∧ AllPure owner xs := by
  simp [AllPure]

@[simp] private theorem allPure_append (owner : L.Symbols → ι) (xs ys : List (Tagged L α ι)) :
    AllPure owner (xs ++ ys) ↔ AllPure owner xs ∧ AllPure owner ys := by
  simp only [AllPure, List.forall_mem_append]

@[simp] private theorem allPure_gather (owner : L.Symbols → ι) {n : ℕ}
    (xs : Fin n → List (Tagged L α ι)) : AllPure owner (gather xs) ↔ ∀ a, AllPure owner (xs a) := by
  simp only [AllPure, mem_gather, forall_exists_index]
  exact forall_comm

private theorem pure_purifyTerm [DecidableEq ι] (owner : L.Symbols → ι) (i : ι) (p : List ℕ)
    (t : L.Term α) : TermPure owner i (purifyTerm owner i p t).1 ∧
      AllPure owner (purifyTerm owner i p t).2 := by
  induction t generalizing i p with
  | var x => simp [purifyTerm]
  | @func n f ts ih =>
    let j := funOwner owner f
    have ht := pure_func owner f (fun a ↦ (ih a j (p ++ [a.val])).1)
    have he := (allPure_gather owner _).mpr fun a ↦ (ih a j (p ++ [a.val])).2
    by_cases h : funOwner owner f = i
    · subst i
      simpa only [purifyTerm, ite_true] using And.intro ht he
    · simpa only [purifyTerm, ite_eq_right h, allPure_cons] using
        And.intro (pure_fresh (α := α) owner i p)
          (And.intro (pure_equal owner true (pure_fresh owner j p) ht) he)

private theorem pure_if_variable [DecidableEq ι] (owner : L.Symbols → ι) (i j : ι) (p : List ℕ)
    (t : L.Term α) (h : isVariable t = true) : TermPure owner i (purifyTerm owner j p t).1 := by
  cases t <;> simp_all [isVariable, purifyTerm]

private theorem pure_purifyLiteral [DecidableEq ι] (owner : L.Symbols → ι) (fallback : ι)
    (p : List ℕ) (l : Literal L α) : AllPure owner (purifyLiteral owner fallback p l) := by
  cases l with
  | rel b R ts =>
    simp only [purifyLiteral, allPure_cons, allPure_gather]
    exact ⟨pure_rel owner b R (fun a ↦ (pure_purifyTerm owner _ _ (ts a)).1),
      fun a ↦ (pure_purifyTerm owner _ _ (ts a)).2⟩
  | equal b t u =>
    have ht := pure_purifyTerm owner (topOwner owner fallback t) (p ++ [0]) t
    have hu := pure_purifyTerm owner (topOwner owner fallback u) (p ++ [1]) u
    simp only [purifyLiteral, allPure_append]
    refine ⟨⟨?_, ht.2⟩, hu.2⟩
    split
    · simpa only [allPure_cons, allPure_nil, and_true] using
        pure_equal owner b (pure_if_variable owner _ _ _ t ‹_›) hu.1
    split
    · simpa only [allPure_cons, allPure_nil, and_true] using
        pure_equal owner b ht.1 (pure_if_variable owner _ _ _ u ‹_›)
    split <;> simp only [allPure_cons, allPure_nil, and_true]
    · exact ⟨pure_equal owner true (pure_fresh _ _ _) ht.1,
        pure_equal owner true (pure_fresh _ _ _) hu.1⟩
    · exact ⟨pure_equal owner true (pure_fresh _ _ _) ht.1,
        pure_equal owner true (pure_fresh _ _ _) hu.1,
        pure_equal owner false (pure_fresh _ _ _) (pure_fresh _ _ _)⟩

/-- Each output block uses only nonlogical symbols owned by its component. In particular,
variables and the equality sign do not constrain the block in which a literal may occur. -/
theorem purify_pure [DecidableEq ι] (owner : L.Symbols → ι) (fallback i : ι)
    (φ : List (Literal L α)) {l : Literal L (α ⊕ List ℕ)} (hl : l ∈ purify owner fallback φ i)
    {s : L.Symbols} (hs : s ∈ formulaSymbols l.toFormula) : owner s = i := by
  obtain ⟨⟨j, l'⟩, hm, rfl⟩ := List.mem_map.mp hl
  obtain ⟨h, hj⟩ := List.mem_filter.mp hm
  have hj' : j = i := by simpa using hj
  subst j
  obtain ⟨k, hk⟩ := mem_gather.mp h
  exact pure_purifyLiteral owner fallback [k.val] (φ.get k) _ hk s hs

private def AllRealize [L.Structure M] (v : Fresh α → M) (ls : List (Tagged L α ι)) : Prop :=
  ∀ x ∈ ls, x.2.toFormula.Realize v

@[simp] private theorem allRealize_nil [L.Structure M] (v : Fresh α → M) :
    AllRealize (L := L) (ι := ι) v [] := by simp [AllRealize]

@[simp] private theorem allRealize_cons [L.Structure M] (v : Fresh α → M) (x : Tagged L α ι)
    (xs : List (Tagged L α ι)) :
    AllRealize v (x :: xs) ↔ x.2.toFormula.Realize v ∧ AllRealize v xs := by
  simp [AllRealize]

@[simp] private theorem allRealize_append [L.Structure M] (v : Fresh α → M)
    (xs ys : List (Tagged L α ι)) :
    AllRealize v (xs ++ ys) ↔ AllRealize v xs ∧ AllRealize v ys := by
  simp only [AllRealize, List.forall_mem_append]

@[simp] private theorem allRealize_gather [L.Structure M] (v : Fresh α → M) {n : ℕ}
    (xs : Fin n → List (Tagged L α ι)) :
    AllRealize v (gather xs) ↔ ∀ a, AllRealize v (xs a) := by
  simp only [AllRealize, mem_gather, forall_exists_index]
  exact forall_comm

private theorem allRealize_taggedPurify [DecidableEq ι] [L.Structure M] (v : Fresh α → M)
    (owner : L.Symbols → ι) (fallback : ι) (φ : List (Literal L α)) :
    AllRealize v (taggedPurify owner fallback φ) ↔
      ∀ i, ∀ l ∈ purify owner fallback φ i, l.toFormula.Realize v := by
  constructor
  · intro h i l hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    exact h x (List.mem_filter.mp hx).1
  · intro h x hx
    apply h x.1 x.2
    exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp⟩, rfl⟩

private theorem realize_fresh [L.Structure M] (ρ : α → M) (w : List ℕ → M) (p : List ℕ) :
    (fresh p : L.Term (Fresh α)).realize (Sum.elim ρ w) = w p := rfl

-- Given the defining equations, every rebuilt term has its original value, independently of how
-- the fresh assignment was chosen.
private theorem realize_purifyTerm [DecidableEq ι] [L.Structure M] (owner : L.Symbols → ι)
    (i : ι) (p : List ℕ) (t : L.Term α) (ρ : α → M) (w : List ℕ → M)
    (h : AllRealize (Sum.elim ρ w) (purifyTerm owner i p t).2) :
    (purifyTerm owner i p t).1.realize (Sum.elim ρ w) = t.realize ρ := by
  induction t generalizing i p with
  | var x => rfl
  | @func n f ts ih =>
    let j := funOwner owner f
    let args := fun a : Fin n ↦ purifyTerm owner j (p ++ [a.val]) (ts a)
    let u := Term.func f fun a ↦ (args a).1
    have rebuild (he : ∀ a, AllRealize (Sum.elim ρ w) (args a).2) :
        u.realize (Sum.elim ρ w) = (Term.func f ts).realize ρ := by
      simp only [u, Term.realize_func]
      congr 1
      funext a
      exact ih a j (p ++ [a.val]) (he a)
    by_cases hj : funOwner owner f = i
    · have he : ∀ a, AllRealize (Sum.elim ρ w) (args a).2 := by
        simpa only [purifyTerm, ite_eq_left hj, allRealize_gather] using h
      simpa only [purifyTerm, ite_eq_left hj] using rebuild he
    · have he : w p = u.realize (Sum.elim ρ w) ∧
          ∀ a, AllRealize (Sum.elim ρ w) (args a).2 := by
        simpa only [purifyTerm, ite_eq_right hj, allRealize_cons, allRealize_gather, realize_equal,
          ↓reduceIte, realize_fresh] using h
      simpa only [purifyTerm, ite_eq_right hj, realize_fresh] using he.1.trans (rebuild he.2)

-- Trace a fresh address back to its source term. Only the behavior at actual term occurrences
-- matters; all other addresses are ignored by the output.
private def termValueAt [L.Structure M] (ρ : α → M) (t : L.Term α) (address : List ℕ) : Option M :=
  match address with
  | [] => some (t.realize ρ)
  | a :: rest => match t with
    | .var _ => none
    | .func _ ts => if h : a < _ then termValueAt ρ (ts ⟨a, h⟩) rest else none
termination_by structural address

private def literalValueAt [L.Structure M] (ρ : α → M) (l : Literal L α) : List ℕ → Option M
  | a :: rest => match l with
    | .equal _ t u => if a = 0 then termValueAt ρ t rest
      else if a = 1 then termValueAt ρ u rest else none
    | @Literal.rel _ _ _ n _ ts =>
      if h : a < n then termValueAt ρ (ts ⟨a, h⟩) rest else none
  | [] => none

/-- Suppose `g q = f (a :: q)` for every `q` and `w (p ++ q) = m` whenever `f q = some m`.
Then `w ((p ++ [a]) ++ q) = m` whenever `g q = some m`. -/
private theorem shift_address {f g : List ℕ → Option M} {w : List ℕ → M} {p : List ℕ} {a : ℕ}
    (hg : ∀ q, g q = f (a :: q)) (h : ∀ q m, f q = some m → w (p ++ q) = m) :
    ∀ q m, g q = some m → w ((p ++ [a]) ++ q) = m := by
  intro q m hm
  simpa only [List.append_assoc, List.singleton_append] using h (a :: q) m ((hg q).symm.trans hm)

-- An assignment which gives every term address the value of its source term simultaneously
-- realizes all the defining equations.
private theorem realize_purifyTerm_defs [DecidableEq ι] [L.Structure M] (owner : L.Symbols → ι)
    (i : ι) (p : List ℕ) (t : L.Term α) (ρ : α → M) (w : List ℕ → M)
    (h : ∀ q m, termValueAt ρ t q = some m → w (p ++ q) = m) :
    AllRealize (Sum.elim ρ w) (purifyTerm owner i p t).2 := by
  induction t generalizing i p with
  | var x => simp [purifyTerm]
  | @func n f ts ih =>
    let j := funOwner owner f
    let args := fun a : Fin n ↦ purifyTerm owner j (p ++ [a.val]) (ts a)
    have defs (a : Fin n) : AllRealize (Sum.elim ρ w) (args a).2 :=
      ih a j (p ++ [a.val]) (shift_address (fun q ↦ by simp [termValueAt, a.isLt]) h)
    by_cases hj : funOwner owner f = i
    · simpa only [purifyTerm, ite_eq_left hj, allRealize_gather] using defs
    · simp only [purifyTerm, ite_eq_right hj, allRealize_cons, allRealize_gather, realize_equal,
        ↓reduceIte, realize_fresh]
      refine ⟨?_, defs⟩
      rw [show w p = (Term.func f ts).realize ρ from
        by simpa only [List.append_nil] using h [] _ rfl]
      simp only [Term.realize_func]
      congr 1
      funext a
      exact (realize_purifyTerm owner j (p ++ [a.val]) (ts a) ρ w (defs a)).symm

-- After the defining equations are realized, only the principal signed atom remains to check.
private theorem realize_purifyLiteral [DecidableEq ι] [L.Structure M] (owner : L.Symbols → ι)
    (fallback : ι) (p : List ℕ) (l : Literal L α) (ρ : α → M) (w : List ℕ → M)
    (h : AllRealize (Sum.elim ρ w) (purifyLiteral owner fallback p l)) : l.toFormula.Realize ρ := by
  cases l with
  | rel b R ts =>
    simp only [purifyLiteral, allRealize_cons, allRealize_gather, realize_rel] at h
    simp only [realize_rel]
    simpa only [fun a ↦ realize_purifyTerm owner (relOwner owner R) (p ++ [a.val])
      (ts a) ρ w (h.2 a)] using h.1
  | equal b t u =>
    simp only [purifyLiteral, allRealize_append] at h
    have ht := realize_purifyTerm owner (topOwner owner fallback t) (p ++ [0]) t ρ w h.1.2
    have hu := realize_purifyTerm owner (topOwner owner fallback u) (p ++ [1]) u ρ w h.2
    have hm := h.1.1
    simp only [realize_equal]
    split at hm
    · simpa only [allRealize_cons, allRealize_nil, and_true, realize_equal, ht, hu] using hm
    split at hm
    · simpa only [allRealize_cons, allRealize_nil, and_true, realize_equal, ht, hu] using hm
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, allRealize_cons, allRealize_nil, and_true,
        realize_equal, realize_fresh, ht, hu] at hm ⊢
      exact hm.2.2.comp (fun e ↦ hm.1.trans (e.trans hm.2.1.symm))
    | true =>
      simp only [↓reduceIte, allRealize_cons, allRealize_nil, and_true, realize_equal,
        realize_fresh, ht, hu] at hm ⊢
      exact hm.1.symm.trans hm.2

private theorem realize_purifyLiteral_of [DecidableEq ι] [L.Structure M] (owner : L.Symbols → ι)
    (fallback : ι) (p : List ℕ) (l : Literal L α) (ρ : α → M) (w : List ℕ → M)
    (h : ∀ q m, literalValueAt ρ l q = some m → w (p ++ q) = m) (hl : l.toFormula.Realize ρ) :
    AllRealize (Sum.elim ρ w) (purifyLiteral owner fallback p l) := by
  cases l with
  | rel b R ts =>
    have defs (a : Fin _) : AllRealize (Sum.elim ρ w)
        (purifyTerm owner (relOwner owner R) (p ++ [a.val]) (ts a)).2 :=
      realize_purifyTerm_defs owner (relOwner owner R) (p ++ [a.val]) (ts a) ρ w
        (shift_address (fun q ↦ by simp [literalValueAt, a.isLt]) h)
    simp only [purifyLiteral, allRealize_cons, allRealize_gather, realize_rel]
    refine ⟨?_, defs⟩
    simpa only [fun a ↦ (realize_purifyTerm owner (relOwner owner R) (p ++ [a.val])
      (ts a) ρ w (defs a)).symm] using (realize_rel ρ b R ts).mp hl
  | equal b t u =>
    have atLeft := shift_address (g := termValueAt ρ t) (a := 0) (fun _ ↦ rfl) h
    have atRight := shift_address (g := termValueAt ρ u) (a := 1) (fun _ ↦ rfl) h
    have et := realize_purifyTerm_defs owner (topOwner owner fallback t) (p ++ [0]) t ρ w atLeft
    have eu := realize_purifyTerm_defs owner (topOwner owner fallback u) (p ++ [1]) u ρ w atRight
    have ht := realize_purifyTerm owner (topOwner owner fallback t) (p ++ [0]) t ρ w et
    have hu := realize_purifyTerm owner (topOwner owner fallback u) (p ++ [1]) u ρ w eu
    have wt : w (p ++ [0]) = t.realize ρ := by simpa only [List.append_nil] using atLeft [] _ rfl
    have wu : w (p ++ [1]) = u.realize ρ := by simpa only [List.append_nil] using atRight [] _ rfl
    simp only [purifyLiteral, allRealize_append]
    refine ⟨⟨?_, et⟩, eu⟩
    split
    · simpa only [allRealize_cons, allRealize_nil, and_true, realize_equal, ht, hu] using
        (realize_equal ρ b t u).mp hl
    split
    · simpa only [allRealize_cons, allRealize_nil, and_true, realize_equal, ht, hu] using
        (realize_equal ρ b t u).mp hl
    cases b with
    | false =>
      simpa only [Bool.false_eq_true, ↓reduceIte, allRealize_cons, allRealize_nil, and_true,
        realize_equal, realize_fresh, ht, hu, wt, wu, true_and] using
        (realize_equal ρ false t u).mp hl
    | true =>
      simpa only [↓reduceIte, allRealize_cons, allRealize_nil, and_true, realize_equal,
        realize_fresh, ht, hu, wt, true_and] using (realize_equal ρ true t u).mp hl

private def inputValueAt [L.Structure M] (ρ : α → M) (φ : List (Literal L α)) : List ℕ → Option M
  | k :: rest => if h : k < φ.length then literalValueAt ρ (φ.get ⟨k, h⟩) rest else none
  | [] => none

/-- In a fixed first-order structure and at a fixed assignment of the original variables,
the input conjunction holds if and only if a single assignment of the fresh variables makes
all purified blocks hold. The addresses not used in the finite output are immaterial. -/
theorem realize_purify_iff [DecidableEq ι] [L.Structure M] [Nonempty M]
    (owner : L.Symbols → ι) (fallback : ι) (φ : List (Literal L α)) (ρ : α → M) :
    (∀ l ∈ φ, l.toFormula.Realize ρ) ↔ ∃ w : List ℕ → M,
      ∀ i, ∀ l ∈ purify owner fallback φ i, l.toFormula.Realize (Sum.elim ρ w) := by
  constructor
  · intro h
    obtain ⟨d⟩ := ‹Nonempty M›
    let w := fun p ↦ (inputValueAt ρ φ p).getD d
    refine ⟨w, (allRealize_taggedPurify _ _ _ _).mp ?_⟩
    unfold taggedPurify
    rw [allRealize_gather]
    intro k
    apply realize_purifyLiteral_of
    · intro q m hm
      have hm' : literalValueAt ρ φ[k.val] q = some m := hm
      simp [w, inputValueAt, k.isLt, hm']
    · exact h _ (List.get_mem _ _)
  · rintro ⟨w, hw⟩ l hl
    have h := (allRealize_taggedPurify (Sum.elim ρ w) owner fallback φ).mpr hw
    unfold taggedPurify at h
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hl
    exact realize_purifyLiteral owner fallback [k.val] (φ.get k) ρ w
      ((allRealize_gather _ _).mp h k)


/-- **Purification into separate form.** Let `owner` split the nonlogical symbols of `L` into
pairwise disjoint signatures `Σ i`, `i : ι`; equality is a logical symbol and has no owner.
For a conjunction `φ` of literals, the blocks `purify owner fallback φ i` form its separate
form: every literal of block `i` uses only symbols of `Σ i`, and block `i` is empty when no
literal needs it. In every nonempty `L`-structure `M` and at every assignment `ρ` of the
original variables, `φ` holds exactly when some assignment `w` of the fresh variables makes all
blocks hold, so `φ` is equivalent to its separate form with the fresh variables existentially
quantified. Consequently `φ` is satisfiable in `M` if and only if its separate form is.

An equation between two nonvariable terms is split through one fresh variable equated with both
sides, as in the source. A disequation between two nonvariable terms is split by naming both
sides with fresh variables and keeping the disequation between the names (derived here; the
source treats only equations this way).

Source: [C. Tinelli and M. Harandi, *A new correctness proof of the Nelson–Oppen combination
procedure* (§2, separation procedure p. 4, Proposition 2.1 p. 5)][tinelli1996nelsonoppen]. -/
theorem purify_separate_form [DecidableEq ι] [L.Structure M] [Nonempty M]
    (owner : L.Symbols → ι) (fallback : ι) (φ : List (Literal L α)) :
    (∀ i, ∀ l ∈ purify owner fallback φ i, ∀ s ∈ formulaSymbols l.toFormula, owner s = i) ∧
    (∀ ρ : α → M, (∀ l ∈ φ, l.toFormula.Realize ρ) ↔ ∃ w : List ℕ → M,
      ∀ i, ∀ l ∈ purify owner fallback φ i, l.toFormula.Realize (Sum.elim ρ w)) ∧
    ((∃ ρ : α → M, ∀ l ∈ φ, l.toFormula.Realize ρ) ↔ ∃ ρ' : α ⊕ List ℕ → M,
      ∀ i, ∀ l ∈ purify owner fallback φ i, l.toFormula.Realize ρ') := by
  refine ⟨fun i _ hl _ hs ↦ purify_pure owner fallback i φ hl hs,
    realize_purify_iff owner fallback φ, ⟨?_, ?_⟩⟩
  · rintro ⟨ρ, h⟩
    obtain ⟨w, hw⟩ := (realize_purify_iff owner fallback φ ρ).mp h
    exact ⟨Sum.elim ρ w, hw⟩
  · rintro ⟨ρ', h⟩
    refine ⟨ρ' ∘ Sum.inl, (realize_purify_iff owner fallback φ _).mpr ⟨ρ' ∘ Sum.inr, ?_⟩⟩
    simpa only [Sum.elim_comp_inl_inr] using h

end Cslib.AutomatedReasoning.TheoryPurification
