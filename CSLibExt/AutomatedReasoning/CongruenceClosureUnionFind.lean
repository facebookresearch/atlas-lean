/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Data.UnionFind.Lemmas
public import MathlibExt.Logic.CongruenceClosure
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Function.Iterate

import all Batteries.Data.UnionFind.Basic
import CSLibExt.Algorithms.Lean.DataStructures.UnionFind.Rank

/-!
# Congruence closure by union-find

A union-find implementation of the congruence-closure algorithm on ground terms built from
constants by one binary application `app` (`GTerm`). Starting from singleton classes on the
subterms `S` of a finite set of equations `E`, it merges the two sides of each equation and
then sweeps `|S|² + 1` times over the pairs of terms of `S`, merging two applications whose
arguments are pairwise equivalent.

The algorithm terminates: one more sweep leaves the induced equivalence relation unchanged,
since each sweep that merges classes adds an equivalent pair of nodes, and there are at most
`|S|²` of them. It is sound: every merge it makes follows from `E` by the rules of the
congruence closure. It is complete: the classes of the result are a model of `E` (with a
default value for pairs of argument classes not represented by any application in the subterm
set), so every semantic consequence of `E` between terms of `S` holds in them.

## Main definitions

* `Cslib.CongruenceClosureWanted.congruenceClosureUF`: the algorithm.

## Main results

* `Cslib.CongruenceClosureWanted.congruenceClosure_unionFind_correct`: the algorithm
  terminates, and two terms of `S` end in the same class if and only if the congruence
  closure of `E` relates them, if and only if `E` entails their equation.

## References

* G. Nelson and D. C. Oppen, "Fast decision procedures based on congruence closure",
  Journal of the ACM 27(2):356–364, 1980.
* R. Nieuwenhuis and A. Oliveras, "Fast congruence closure and extensions", Information and
  Computation 205(4):557–580, 2007, Section 2 and Section 3.1.1, Proposition 4.
* M. Fredrikson, "Deciding uninterpreted functions (and arrays)", lecture notes for 15-414,
  Carnegie Mellon University, 2023, Section 4.1.
* D. Kroening and O. Strichman, *Decision Procedures: An Algorithmic Point of View*, 2nd ed.,
  Springer, 2016.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.CongruenceClosureWanted

open MetaMathlibExt

attribute [local instance] Classical.propDecidable

/-- **Subterms of a ground term**: the term itself and, for an application, the subterms
of both of its sides. -/
noncomputable def subterms : GTerm → Finset GTerm
  | .const c => {.const c}
  | .app t s => insert (GTerm.app t s) (subterms t ∪ subterms s)

/-- **Subterms of a set of equations**: the finite set of subterms of the two sides of the
equations in `E`. -/
noncomputable def subtermClosure (E : Finset (GTerm × GTerm)) : Finset GTerm :=
  E.biUnion (fun e => subterms e.1 ∪ subterms e.2)

/-- **Semantic entailment of a ground equation**: `E ⊨ s = t`, that is, every interpretation
of the constants (`f`) and of `app` (`op`) in a type `D` that satisfies every equation of `E`
equates `s` and `t`. -/
noncomputable def entails (E : Finset (GTerm × GTerm)) (s t : GTerm) : Prop :=
  ∀ (D : Type) (f : ℕ → D) (op : D → D → D),
    (∀ e ∈ E, GTerm.eval f op e.1 = GTerm.eval f op e.2) →
    GTerm.eval f op s = GTerm.eval f op t

/-- **Number of union-find nodes**: the cardinality of `subtermClosure E`, the set of
subterms of the equations `E`. -/
noncomputable def ufSize (E : Finset (GTerm × GTerm)) : ℕ :=
  Fintype.card ↥(subtermClosure E)

/-- **Union-find node of a term**: the index of a term of `subtermClosure E`, the set of
subterms of the equations `E`, under a fixed enumeration of that set, and `0` for a term
outside it. -/
noncomputable def termIndex (E : Finset (GTerm × GTerm)) (s : GTerm) : ℕ :=
  if h : s ∈ subtermClosure E then
    (Fintype.equivFin ↥(subtermClosure E) ⟨s, h⟩).val
  else 0

/-- **Initial union-find structure**: `ufSize E` isolated nodes, a singleton class for each
term of `subtermClosure E`, the set of subterms of the equations `E`. -/
noncomputable def initUF (E : Finset (GTerm × GTerm)) : Batteries.UnionFind :=
  (List.range (ufSize E)).foldl (fun uf _ => uf.push) Batteries.UnionFind.empty

/-- **Union of the equations**: starting from `initUF E`, merge the classes of the nodes of
`s` and `t` for each equation `(s, t)` of `E`. -/
noncomputable def unionEquations (E : Finset (GTerm × GTerm)) : Batteries.UnionFind :=
  E.toList.foldl (fun uf e => uf.union! (termIndex E e.1) (termIndex E e.2)) (initUF E)

/-- **Congruence merge of two applications**: for `s = app s₁ s₂` and `t = app t₁ t₂`,
merge the classes of the nodes of `s` and `t` when the nodes of `s₁` and `t₁` and those of
`s₂` and `t₂` are already in the same classes; otherwise no classes are merged. -/
noncomputable def mergeIfCongruent (E : Finset (GTerm × GTerm))
    (uf : Batteries.UnionFind) (s t : GTerm) : Batteries.UnionFind :=
  match s, t with
  | GTerm.app s₁ s₂, GTerm.app t₁ t₂ =>
    let (uf₁, b₁) := uf.checkEquivD (termIndex E s₁) (termIndex E t₁)
    let (uf₂, b₂) := uf₁.checkEquivD (termIndex E s₂) (termIndex E t₂)
    if b₁ && b₂ then uf₂.union! (termIndex E s) (termIndex E t) else uf₂
  | _, _ => uf

/-- **Congruence sweep**: `mergeIfCongruent E` applied to every ordered pair of terms of
`subtermClosure E`, the set of subterms of the equations `E`. -/
noncomputable def congrStep (E : Finset (GTerm × GTerm))
    (uf : Batteries.UnionFind) : Batteries.UnionFind :=
  let S := (subtermClosure E).toList
  S.foldl (fun uf s => S.foldl (fun uf t => mergeIfCongruent E uf s t) uf) uf

/-- **Repeated congruence sweeps**: `congrStep E` applied `fuel` times. -/
noncomputable def congrClosureAux (E : Finset (GTerm × GTerm)) :
    ℕ → Batteries.UnionFind → Batteries.UnionFind
  | 0, uf => uf
  | fuel + 1, uf => congrClosureAux E fuel (congrStep E uf)

/-- **Congruence-closure algorithm by union-find**: start from `unionEquations E`, the
singleton classes on `subtermClosure E` (the set of subterms of the equations `E`) merged
along each equation of `E`, then run `ufSize E * ufSize E + 1` congruence sweeps
(`congrClosureAux`). -/
noncomputable def congruenceClosureUF (E : Finset (GTerm × GTerm)) : Batteries.UnionFind :=
  congrClosureAux E (ufSize E * ufSize E + 1) (unionEquations E)

/-! ### Union-find operations -/

open Batteries

private theorem equiv_iff_rootD (uf : UnionFind) (a b : ℕ) :
    uf.Equiv a b ↔ uf.rootD a = uf.rootD b := Iff.rfl

/-- `union!` on two nodes in range unites their classes and keeps the size. -/
private theorem union!_spec {uf : UnionFind} {x y : ℕ} (hx : x < uf.size) (hy : y < uf.size) :
    (uf.union! x y).size = uf.size ∧ ∀ a b, (uf.union! x y).Equiv a b ↔
      uf.Equiv a b ∨ uf.Equiv a x ∧ uf.Equiv y b ∨ uf.Equiv a y ∧ uf.Equiv x b := by
  have h : uf.union! x y = uf.union ⟨x, hx⟩ ⟨y, hy⟩ := by
    simp [UnionFind.union!, hx, hy]
  rw [h]
  exact ⟨Cslib.Algorithms.Lean.UnionByRank.size_union _ _ _, fun a b => UnionFind.equiv_union⟩

private theorem findD_spec (uf : UnionFind) (x : ℕ) :
    (uf.findD x).1.size = uf.size ∧ (∀ i, (uf.findD x).1.rootD i = uf.rootD i) ∧
      (uf.findD x).2 = uf.rootD x := by
  unfold UnionFind.findD
  split
  · rename_i hx
    have h1 := uf.find_size ⟨x, hx⟩
    have h2 := uf.find_root_2 ⟨x, hx⟩
    have h3 := uf.find_root_1 ⟨x, hx⟩
    revert h1 h2 h3
    rcases uf.find ⟨x, hx⟩ with ⟨s, r, hr⟩
    intro h1 h2 h3
    exact ⟨h1, h3, h2⟩
  · rename_i hx
    refine ⟨rfl, fun _ => rfl, ?_⟩
    simp [UnionFind.rootD, hx]

/-- `checkEquivD` keeps the roots and the size, and reports whether the nodes are
equivalent. -/
private theorem checkEquivD_spec (uf : UnionFind) (x y : ℕ) :
    (uf.checkEquivD x y).1.size = uf.size ∧
      (∀ i, (uf.checkEquivD x y).1.rootD i = uf.rootD i) ∧
      ((uf.checkEquivD x y).2 = true ↔ uf.Equiv x y) := by
  unfold UnionFind.checkEquivD
  obtain ⟨hs₁, hr₁, hx₁⟩ := findD_spec uf x
  obtain ⟨hs₂, hr₂, hx₂⟩ := findD_spec (uf.findD x).1 y
  revert hs₁ hr₁ hx₁ hs₂ hr₂ hx₂
  rcases uf.findD x with ⟨s₁, r₁⟩
  intro hs₁ hr₁ hx₁ hs₂ hr₂ hx₂
  dsimp only at hs₁ hr₁ hx₁ hs₂ hr₂ hx₂ ⊢
  revert hs₂ hr₂ hx₂
  rcases s₁.findD y with ⟨s₂, r₂⟩
  intro hs₂ hr₂ hx₂
  dsimp only at hs₂ hr₂ hx₂ ⊢
  refine ⟨hs₂.trans hs₁, fun i => (hr₂ i).trans (hr₁ i), ?_⟩
  rw [beq_iff_eq, hx₁, hx₂, hr₁, equiv_iff_rootD]

/-- Out of range of a union-find structure, a node is equivalent only to itself. -/
private theorem equiv_iff_eq_of_size {uf : UnionFind} {n a b : ℕ} (hsz : uf.size = n)
    (h : n ≤ a ∨ n ≤ b) : uf.Equiv a b ↔ a = b := by
  have hroot : ∀ c, n ≤ c → uf.rootD c = c := fun c hc => by
    simp [UnionFind.rootD, show ¬ c < uf.size by omega]
  have hlt : ∀ c, c < n → uf.rootD c < n := fun c hc => by
    rw [← hsz]; exact UnionFind.rootD_lt.mpr (by omega)
  rw [equiv_iff_rootD]
  rcases h with ha | hb
  · rw [hroot a ha]
    by_cases hb : b < n
    · have := hlt b hb; constructor <;> intro h <;> omega
    · rw [hroot b (by omega)]
  · rw [hroot b hb]
    by_cases ha : a < n
    · have := hlt a ha; constructor <;> intro h <;> omega
    · rw [hroot a (by omega)]

/-! ### Folds -/

private theorem foldl_induction {α β : Type} (P : α → Prop) (g : α → β → α) (l : List β)
    (h : ∀ y b, b ∈ l → P y → P (g y b)) (x : α) (hx : P x) : P (l.foldl g x) := by
  induction l generalizing x with
  | nil => exact hx
  | cons b l ih =>
    exact ih (fun y c hc => h y c (List.mem_cons_of_mem _ hc)) _ (h x b (by simp) hx)

private theorem foldl_induction₂ {α β : Type} (P : α → α → Prop) (g : α → β → α)
    (l : List β) (h : ∀ y y' b, b ∈ l → P y y' → P (g y b) (g y' b)) (x x' : α)
    (hx : P x x') : P (l.foldl g x) (l.foldl g x') := by
  induction l generalizing x x' with
  | nil => exact hx
  | cons b l ih =>
    exact ih (fun y y' c hc => h y y' c (List.mem_cons_of_mem _ hc)) _ _
      (h x x' b (by simp) hx)

/-- A property `Q` that the step at `b₀` establishes, and every step keeps, holds after the
fold, as long as `P` is an invariant of the steps. -/
private theorem foldl_mem {α β : Type} (P Q : α → Prop) (g : α → β → α) (l : List β)
    {b₀ : β} (hb₀ : b₀ ∈ l) (hP : ∀ y b, b ∈ l → P y → P (g y b))
    (hQ : ∀ y b, b ∈ l → P y → Q y → Q (g y b)) (h₀ : ∀ y, P y → Q (g y b₀)) (x : α)
    (hx : P x) : Q (l.foldl g x) := by
  induction l generalizing x with
  | nil => simp at hb₀
  | cons b l ih =>
    rw [List.foldl_cons]
    by_cases hb : b₀ = b
    · subst hb
      refine (foldl_induction (fun y => P y ∧ Q y) g l (fun y c hc hy => ?_) _
        ⟨hP x b₀ (by simp) hx, h₀ x hx⟩).2
      exact ⟨hP y c (List.mem_cons_of_mem _ hc) hy.1,
        hQ y c (List.mem_cons_of_mem _ hc) hy.1 hy.2⟩
    · exact ih ((List.mem_cons.mp hb₀).resolve_left hb)
        (fun y c hc => hP y c (List.mem_cons_of_mem _ hc))
        (fun y c hc => hQ y c (List.mem_cons_of_mem _ hc)) _ (hP x b (by simp) hx)

/-! ### Subterms and indices -/

private theorem mem_subterms_self (t : GTerm) : t ∈ subterms t := by
  cases t <;> simp [subterms]

private theorem mem_subterms_of_app {u v w : GTerm} (h : GTerm.app u v ∈ subterms w) :
    u ∈ subterms w ∧ v ∈ subterms w := by
  induction w with
  | const c => simp [subterms] at h
  | app w₁ w₂ ih₁ ih₂ =>
    simp only [subterms, Finset.mem_insert, Finset.mem_union] at h ⊢
    rcases h with h | h | h
    · cases h
      exact ⟨.inr (.inl (mem_subterms_self _)), .inr (.inr (mem_subterms_self _))⟩
    · exact ⟨.inr (.inl (ih₁ h).1), .inr (.inl (ih₁ h).2)⟩
    · exact ⟨.inr (.inr (ih₂ h).1), .inr (.inr (ih₂ h).2)⟩

private theorem mem_subtermClosure_of_app {E : Finset (GTerm × GTerm)} {u v : GTerm}
    (h : GTerm.app u v ∈ subtermClosure E) :
    u ∈ subtermClosure E ∧ v ∈ subtermClosure E := by
  simp only [subtermClosure, Finset.mem_biUnion, Finset.mem_union] at h ⊢
  obtain ⟨e, he, h | h⟩ := h
  · exact ⟨⟨e, he, .inl (mem_subterms_of_app h).1⟩, ⟨e, he, .inl (mem_subterms_of_app h).2⟩⟩
  · exact ⟨⟨e, he, .inr (mem_subterms_of_app h).1⟩, ⟨e, he, .inr (mem_subterms_of_app h).2⟩⟩

private theorem fst_mem_subtermClosure {E : Finset (GTerm × GTerm)} {e : GTerm × GTerm}
    (he : e ∈ E) : e.1 ∈ subtermClosure E :=
  Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_union_left _ (mem_subterms_self _)⟩

private theorem snd_mem_subtermClosure {E : Finset (GTerm × GTerm)} {e : GTerm × GTerm}
    (he : e ∈ E) : e.2 ∈ subtermClosure E :=
  Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_union_right _ (mem_subterms_self _)⟩

private theorem termIndex_lt {E : Finset (GTerm × GTerm)} {s : GTerm}
    (hs : s ∈ subtermClosure E) : termIndex E s < ufSize E := by
  rw [termIndex, dite_eq_left_of_eq_true (eq_true hs)]
  exact Fin.isLt _

private theorem termIndex_inj {E : Finset (GTerm × GTerm)} {s t : GTerm}
    (hs : s ∈ subtermClosure E) (ht : t ∈ subtermClosure E)
    (h : termIndex E s = termIndex E t) : s = t := by
  rw [termIndex, dite_eq_left_of_eq_true (eq_true hs), termIndex,
    dite_eq_left_of_eq_true (eq_true ht)] at h
  exact congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.ext h))

/-! ### The steps of the algorithm -/

/-- The union-find nodes of `s` and `t` are applications whose arguments are pairwise
equivalent. -/
private def Cong (E : Finset (GTerm × GTerm)) (uf : Batteries.UnionFind) (s t : GTerm) :
    Prop :=
  ∃ s₁ s₂ t₁ t₂, s = GTerm.app s₁ s₂ ∧ t = GTerm.app t₁ t₂ ∧
    uf.Equiv (termIndex E s₁) (termIndex E t₁) ∧ uf.Equiv (termIndex E s₂) (termIndex E t₂)

private theorem cong_mono {E : Finset (GTerm × GTerm)} {uf uf' : Batteries.UnionFind}
    {s t : GTerm} (h : ∀ a b, uf.Equiv a b → uf'.Equiv a b) (hc : Cong E uf s t) :
    Cong E uf' s t := by
  obtain ⟨s₁, s₂, t₁, t₂, hs, ht, h₁, h₂⟩ := hc
  exact ⟨s₁, s₂, t₁, t₂, hs, ht, h _ _ h₁, h _ _ h₂⟩

private theorem cong_congr {E : Finset (GTerm × GTerm)} {uf uf' : Batteries.UnionFind}
    {s t : GTerm} (h : ∀ a b, uf.Equiv a b ↔ uf'.Equiv a b) :
    Cong E uf s t ↔ Cong E uf' s t :=
  ⟨cong_mono fun a b => (h a b).1, cong_mono fun a b => (h a b).2⟩

/-- `mergeIfCongruent` keeps the size and merges the classes of `s` and `t` exactly when
`Cong` holds. -/
private theorem mergeIfCongruent_spec {E : Finset (GTerm × GTerm)} {uf : Batteries.UnionFind}
    {s t : GTerm} (hs : s ∈ subtermClosure E) (ht : t ∈ subtermClosure E)
    (hsz : uf.size = ufSize E) :
    (mergeIfCongruent E uf s t).size = ufSize E ∧ ∀ a b,
      (mergeIfCongruent E uf s t).Equiv a b ↔ uf.Equiv a b ∨ (Cong E uf s t ∧
        (uf.Equiv a (termIndex E s) ∧ uf.Equiv (termIndex E t) b ∨
          uf.Equiv a (termIndex E t) ∧ uf.Equiv (termIndex E s) b)) := by
  have hnot : ∀ {s t : GTerm}, (∀ s₁ s₂ t₁ t₂, ¬ (s = GTerm.app s₁ s₂ ∧ t = GTerm.app t₁ t₂)) →
      ¬ Cong E uf s t := fun h ⟨s₁, s₂, t₁, t₂, hs, ht, _⟩ => h s₁ s₂ t₁ t₂ ⟨hs, ht⟩
  cases s with
  | const c =>
    refine ⟨hsz, fun a b => ?_⟩
    have hc : ¬ Cong E uf (GTerm.const c) t := hnot fun _ _ _ _ h => by cases h.1
    simp only [mergeIfCongruent, hc, false_and, or_false]
  | app s₁ s₂ =>
    cases t with
    | const c =>
      refine ⟨hsz, fun a b => ?_⟩
      have hc : ¬ Cong E uf (GTerm.app s₁ s₂) (GTerm.const c) :=
        hnot fun _ _ _ _ h => by cases h.2
      simp only [mergeIfCongruent, hc, false_and, or_false]
    | app t₁ t₂ =>
      simp only [mergeIfCongruent]
      obtain ⟨hs₁, hr₁, hb₁⟩ := checkEquivD_spec uf (termIndex E s₁) (termIndex E t₁)
      obtain ⟨hs₂, hr₂, hb₂⟩ := checkEquivD_spec (uf.checkEquivD (termIndex E s₁)
        (termIndex E t₁)).1 (termIndex E s₂) (termIndex E t₂)
      revert hs₁ hr₁ hb₁ hs₂ hr₂ hb₂
      rcases uf.checkEquivD (termIndex E s₁) (termIndex E t₁) with ⟨uf₁, b₁⟩
      intro hs₁ hr₁ hb₁ hs₂ hr₂ hb₂
      dsimp only at hs₁ hr₁ hb₁ hs₂ hr₂ hb₂ ⊢
      revert hs₂ hr₂ hb₂
      rcases uf₁.checkEquivD (termIndex E s₂) (termIndex E t₂) with ⟨uf₂, b₂⟩
      intro hs₂ hr₂ hb₂
      dsimp only at hs₂ hr₂ hb₂ ⊢
      have heq : ∀ a b, uf₂.Equiv a b ↔ uf.Equiv a b := fun a b => by
        rw [equiv_iff_rootD, equiv_iff_rootD, hr₂, hr₂, hr₁, hr₁]
      have hb₂' : b₂ = true ↔ uf.Equiv (termIndex E s₂) (termIndex E t₂) := by
        rw [hb₂, equiv_iff_rootD, equiv_iff_rootD, hr₁, hr₁]
      have hcong : Cong E uf (GTerm.app s₁ s₂) (GTerm.app t₁ t₂) ↔ (b₁ && b₂) = true := by
        rw [Bool.and_eq_true, hb₁, hb₂']
        constructor
        · rintro ⟨_, _, _, _, ⟨⟩, ⟨⟩, h₁, h₂⟩; exact ⟨h₁, h₂⟩
        · rintro ⟨h₁, h₂⟩; exact ⟨_, _, _, _, rfl, rfl, h₁, h₂⟩
      have hsz₂ : uf₂.size = ufSize E := hs₂.trans (hs₁.trans hsz)
      split
      · rename_i hb
        have hu := union!_spec (uf := uf₂) (hsz₂ ▸ termIndex_lt hs) (hsz₂ ▸ termIndex_lt ht)
        refine ⟨hu.1.trans hsz₂, fun a b => ?_⟩
        rw [hu.2, heq, heq, heq, heq, heq]
        simp only [hcong.mpr hb, true_and]
      · rename_i hb
        refine ⟨hsz₂, fun a b => ?_⟩
        rw [heq]
        simp only [show ¬ Cong E uf _ _ from fun h => hb (hcong.mp h), false_and, or_false]

/-- The terms related by a union-find structure: equivalent nodes of terms of
`subtermClosure E` are related by the congruence closure of `E`. -/
private def Sound (E : Finset (GTerm × GTerm)) (uf : Batteries.UnionFind) : Prop :=
  uf.size = ufSize E ∧ ∀ s ∈ subtermClosure E, ∀ t ∈ subtermClosure E,
    uf.Equiv (termIndex E s) (termIndex E t) → CongClosure (fun u v => (u, v) ∈ E) s t

/-- Uniting the classes of two terms related by the congruence closure keeps `Sound`. -/
private theorem sound_union! {E : Finset (GTerm × GTerm)} {uf : Batteries.UnionFind}
    {u v : GTerm} (hu : u ∈ subtermClosure E) (hv : v ∈ subtermClosure E)
    (huv : CongClosure (fun u v => (u, v) ∈ E) u v) (h : Sound E uf) :
    (uf.union! (termIndex E u) (termIndex E v)).size = ufSize E ∧
      ∀ s ∈ subtermClosure E, ∀ t ∈ subtermClosure E,
        (uf.Equiv (termIndex E s) (termIndex E t) ∨
          uf.Equiv (termIndex E s) (termIndex E u) ∧ uf.Equiv (termIndex E v) (termIndex E t) ∨
          uf.Equiv (termIndex E s) (termIndex E v) ∧ uf.Equiv (termIndex E u) (termIndex E t)) →
        CongClosure (fun u v => (u, v) ∈ E) s t := by
  obtain ⟨hsz, hsound⟩ := h
  refine ⟨(union!_spec (hsz ▸ termIndex_lt hu) (hsz ▸ termIndex_lt hv)).1.trans hsz,
    fun s hs t ht h => ?_⟩
  rcases h with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact hsound s hs t ht h
  · exact .trans (hsound s hs u hu h₁) (.trans huv (hsound v hv t ht h₂))
  · exact .trans (hsound s hs v hv h₁) (.trans (.symm huv) (hsound u hu t ht h₂))

private theorem sound_mergeIfCongruent {E : Finset (GTerm × GTerm)} {uf : Batteries.UnionFind}
    {s t : GTerm} (hs : s ∈ subtermClosure E) (ht : t ∈ subtermClosure E) (h : Sound E uf) :
    Sound E (mergeIfCongruent E uf s t) := by
  obtain ⟨hsz, hsound⟩ := h
  obtain ⟨hsz', heq⟩ := mergeIfCongruent_spec hs ht hsz
  refine ⟨hsz', fun s' hs' t' ht' h' => ?_⟩
  rcases (heq _ _).mp h' with h' | ⟨⟨s₁, s₂, t₁, t₂, rfl, rfl, h₁, h₂⟩, h'⟩
  · exact hsound s' hs' t' ht' h'
  · have hst : CongClosure (fun u v => (u, v) ∈ E) (GTerm.app s₁ s₂) (GTerm.app t₁ t₂) :=
      .congr (hsound _ (mem_subtermClosure_of_app hs).1 _ (mem_subtermClosure_of_app ht).1 h₁)
        (hsound _ (mem_subtermClosure_of_app hs).2 _ (mem_subtermClosure_of_app ht).2 h₂)
    rcases h' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .trans (hsound _ hs' _ hs h₁) (.trans hst (hsound _ ht _ ht' h₂))
    · exact .trans (hsound _ hs' _ ht h₁) (.trans (.symm hst) (hsound _ hs _ ht' h₂))

private theorem mergeIfCongruent_mono {E : Finset (GTerm × GTerm)} {uf₀ uf : Batteries.UnionFind}
    {s t : GTerm} (hs : s ∈ subtermClosure E) (ht : t ∈ subtermClosure E)
    (h : uf.size = ufSize E ∧ ∀ a b, uf₀.Equiv a b → uf.Equiv a b) :
    (mergeIfCongruent E uf s t).size = ufSize E ∧
      ∀ a b, uf₀.Equiv a b → (mergeIfCongruent E uf s t).Equiv a b := by
  obtain ⟨hsz', heq⟩ := mergeIfCongruent_spec hs ht h.1
  exact ⟨hsz', fun a b hab => (heq a b).mpr (.inl (h.2 a b hab))⟩

private theorem congrStep_eq (E : Finset (GTerm × GTerm)) (uf : Batteries.UnionFind) :
    congrStep E uf = (subtermClosure E).toList.foldl
      (fun uf s => (subtermClosure E).toList.foldl
        (fun uf t => mergeIfCongruent E uf s t) uf) uf := rfl

/-- A congruence sweep keeps the size and every equivalence. -/
private theorem congrStep_mono {E : Finset (GTerm × GTerm)} {uf₀ uf : Batteries.UnionFind}
    (h : uf.size = ufSize E ∧ ∀ a b, uf₀.Equiv a b → uf.Equiv a b) :
    (congrStep E uf).size = ufSize E ∧ ∀ a b, uf₀.Equiv a b → (congrStep E uf).Equiv a b := by
  rw [congrStep_eq]
  refine foldl_induction (fun y : Batteries.UnionFind =>
    y.size = ufSize E ∧ ∀ a b, uf₀.Equiv a b → y.Equiv a b) _ _ (fun y s hs hy => ?_) _ h
  exact foldl_induction (fun y : Batteries.UnionFind =>
    y.size = ufSize E ∧ ∀ a b, uf₀.Equiv a b → y.Equiv a b) _ _
    (fun y t ht hy => mergeIfCongruent_mono (Finset.mem_toList.mp hs)
      (Finset.mem_toList.mp ht) hy) _ hy

private theorem sound_congrStep {E : Finset (GTerm × GTerm)} {uf : Batteries.UnionFind}
    (h : Sound E uf) : Sound E (congrStep E uf) := by
  rw [congrStep_eq]
  refine foldl_induction (Sound E) _ _ (fun y s hs hy => ?_) _ h
  exact foldl_induction (Sound E) _ _ (fun y t ht hy => sound_mergeIfCongruent
    (Finset.mem_toList.mp hs) (Finset.mem_toList.mp ht) hy) _ hy

/-- The result of a congruence sweep depends only on the classes it starts from. -/
private theorem congrStep_congr {E : Finset (GTerm × GTerm)} {uf uf' : Batteries.UnionFind}
    (hsz : uf.size = ufSize E) (hsz' : uf'.size = ufSize E)
    (h : ∀ a b, uf.Equiv a b ↔ uf'.Equiv a b) :
    ∀ a b, (congrStep E uf).Equiv a b ↔ (congrStep E uf').Equiv a b := by
  let P : Batteries.UnionFind → Batteries.UnionFind → Prop := fun y y' =>
    y.size = ufSize E ∧ y'.size = ufSize E ∧ ∀ a b, y.Equiv a b ↔ y'.Equiv a b
  have hstep : ∀ y y' s t, s ∈ subtermClosure E → t ∈ subtermClosure E → P y y' →
      P (mergeIfCongruent E y s t) (mergeIfCongruent E y' s t) := by
    rintro y y' s t hs ht ⟨hy, hy', hyy'⟩
    obtain ⟨h₁, e₁⟩ := mergeIfCongruent_spec hs ht hy
    obtain ⟨h₂, e₂⟩ := mergeIfCongruent_spec hs ht hy'
    refine ⟨h₁, h₂, fun a b => ?_⟩
    rw [e₁, e₂, cong_congr hyy', hyy', hyy', hyy', hyy', hyy']
  rw [congrStep_eq, congrStep_eq]
  refine (foldl_induction₂ P _ _ (fun y y' s hs hyy' => ?_) _ _ ⟨hsz, hsz', h⟩).2.2
  exact foldl_induction₂ P _ _ (fun z z' t ht hzz' => hstep z z' s t
    (Finset.mem_toList.mp hs) (Finset.mem_toList.mp ht) hzz') _ _ hyy'

/-- A congruence sweep merges the classes of two terms for which `Cong` holds before it. -/
private theorem congrStep_merges {E : Finset (GTerm × GTerm)} {uf : Batteries.UnionFind}
    (hsz : uf.size = ufSize E) {s t : GTerm} (hs : s ∈ subtermClosure E)
    (ht : t ∈ subtermClosure E) (hc : Cong E uf s t) :
    (congrStep E uf).Equiv (termIndex E s) (termIndex E t) := by
  let P : Batteries.UnionFind → Prop := fun y =>
    y.size = ufSize E ∧ ∀ a b, uf.Equiv a b → y.Equiv a b
  let Q : Batteries.UnionFind → Prop := fun y => y.Equiv (termIndex E s) (termIndex E t)
  have hP : ∀ y s' t', s' ∈ subtermClosure E → t' ∈ subtermClosure E → P y →
      P (mergeIfCongruent E y s' t') := fun y s' t' hs' ht' hy =>
    mergeIfCongruent_mono hs' ht' hy
  have hQ : ∀ y s' t', s' ∈ subtermClosure E → t' ∈ subtermClosure E → P y → Q y →
      Q (mergeIfCongruent E y s' t') := fun y s' t' hs' ht' hy hq =>
    ((mergeIfCongruent_spec hs' ht' hy.1).2 _ _).mpr (.inl hq)
  rw [congrStep_eq]
  refine foldl_mem P Q _ _ (Finset.mem_toList.mpr hs) (fun y s' hs' hy => ?_)
    (fun y s' hs' hy hq => ?_) (fun y hy => ?_) _ ⟨hsz, fun _ _ h => h⟩
  · exact foldl_induction P _ _ (fun z t' ht' hz => hP z s' t' (Finset.mem_toList.mp hs')
      (Finset.mem_toList.mp ht') hz) _ hy
  · exact (foldl_induction (fun z => P z ∧ Q z) _ _ (fun z t' ht' hz =>
      ⟨hP z s' t' (Finset.mem_toList.mp hs') (Finset.mem_toList.mp ht') hz.1,
        hQ z s' t' (Finset.mem_toList.mp hs') (Finset.mem_toList.mp ht') hz.1 hz.2⟩)
      _ ⟨hy, hq⟩).2
  · refine foldl_mem P Q _ _ (Finset.mem_toList.mpr ht) (fun z t' ht' hz => ?_)
      (fun z t' ht' hz hq => ?_) (fun z hz => ?_) _ hy
    · exact hP z s t' hs (Finset.mem_toList.mp ht') hz
    · exact hQ z s t' hs (Finset.mem_toList.mp ht') hz hq
    · exact ((mergeIfCongruent_spec hs ht hz.1).2 _ _).mpr
        (.inr ⟨cong_mono hz.2 hc, .inl ⟨.rfl, .rfl⟩⟩)

/-! ### The initial structure and the equations -/

private theorem initUF_spec (E : Finset (GTerm × GTerm)) :
    (initUF E).size = ufSize E ∧ ∀ a b, (initUF E).Equiv a b ↔ a = b := by
  have key : ∀ (l : List ℕ) (uf : Batteries.UnionFind),
      (l.foldl (fun uf _ => uf.push) uf).size = uf.size + l.length ∧
        ∀ a b, (l.foldl (fun uf _ => uf.push) uf).Equiv a b ↔ uf.Equiv a b := by
    intro l
    induction l with
    | nil => intro uf; exact ⟨rfl, fun _ _ => Iff.rfl⟩
    | cons x l ih =>
      intro uf
      obtain ⟨h₁, h₂⟩ := ih uf.push
      refine ⟨?_, fun a b => ?_⟩
      · rw [List.foldl_cons, h₁, Cslib.Algorithms.Lean.UnionByRank.size_push,
          List.length_cons]; omega
      · rw [List.foldl_cons, h₂, UnionFind.equiv_push]
  obtain ⟨h₁, h₂⟩ := key (List.range (ufSize E)) Batteries.UnionFind.empty
  refine ⟨?_, fun a b => ?_⟩
  · rw [initUF, h₁, List.length_range]
    simp [UnionFind.empty, UnionFind.mkEmpty, UnionFind.size]
  · rw [initUF, h₂, UnionFind.equiv_empty]

private theorem sound_initUF (E : Finset (GTerm × GTerm)) : Sound E (initUF E) :=
  ⟨(initUF_spec E).1, fun s hs t ht h => by
    rw [termIndex_inj hs ht (((initUF_spec E).2 _ _).mp h)]
    exact .refl t⟩

private theorem unionEquations_eq (E : Finset (GTerm × GTerm)) :
    unionEquations E = E.toList.foldl
      (fun uf e => uf.union! (termIndex E e.1) (termIndex E e.2)) (initUF E) := rfl

private theorem union!_mono {E : Finset (GTerm × GTerm)} {uf₀ uf : Batteries.UnionFind}
    {e : GTerm × GTerm} (he : e ∈ E)
    (h : uf.size = ufSize E ∧ ∀ a b, uf₀.Equiv a b → uf.Equiv a b) :
    (uf.union! (termIndex E e.1) (termIndex E e.2)).size = ufSize E ∧
      ∀ a b, uf₀.Equiv a b → (uf.union! (termIndex E e.1) (termIndex E e.2)).Equiv a b := by
  have hu := union!_spec (uf := uf) (h.1 ▸ termIndex_lt (fst_mem_subtermClosure he))
    (h.1 ▸ termIndex_lt (snd_mem_subtermClosure he))
  exact ⟨hu.1.trans h.1, fun a b hab => (hu.2 a b).mpr (.inl (h.2 a b hab))⟩

private theorem sound_unionEquations (E : Finset (GTerm × GTerm)) :
    Sound E (unionEquations E) := by
  rw [unionEquations_eq]
  refine foldl_induction (Sound E) _ _ (fun uf e he h => ?_) _ (sound_initUF E)
  have he' := Finset.mem_toList.mp he
  obtain ⟨hsz, hsound⟩ := sound_union! (fst_mem_subtermClosure he')
    (snd_mem_subtermClosure he') (.hyp (by simpa using he')) h
  refine ⟨hsz, fun s hs t ht hst => hsound s hs t ht ?_⟩
  exact ((union!_spec (h.1 ▸ termIndex_lt (fst_mem_subtermClosure he'))
    (h.1 ▸ termIndex_lt (snd_mem_subtermClosure he'))).2 _ _).mp hst

private theorem unionEquations_size (E : Finset (GTerm × GTerm)) :
    (unionEquations E).size = ufSize E := (sound_unionEquations E).1

/-- After the union of the equations, the two sides of each equation are equivalent. -/
private theorem unionEquations_equiv {E : Finset (GTerm × GTerm)} {e : GTerm × GTerm}
    (he : e ∈ E) : (unionEquations E).Equiv (termIndex E e.1) (termIndex E e.2) := by
  rw [unionEquations_eq]
  refine foldl_mem (fun y : Batteries.UnionFind =>
      y.size = ufSize E ∧ ∀ a b, (initUF E).Equiv a b → y.Equiv a b)
    (fun y : Batteries.UnionFind => y.Equiv (termIndex E e.1) (termIndex E e.2)) _ _
    (Finset.mem_toList.mpr he)
    (fun y e' he' hy => union!_mono (Finset.mem_toList.mp he') hy)
    (fun y e' he' hy hq => ?_) (fun y hy => ?_) _ ⟨(initUF_spec E).1, fun _ _ h => h⟩
  · have he'' := Finset.mem_toList.mp he'
    exact ((union!_spec (hy.1 ▸ termIndex_lt (fst_mem_subtermClosure he''))
      (hy.1 ▸ termIndex_lt (snd_mem_subtermClosure he''))).2 _ _).mpr (.inl hq)
  · exact ((union!_spec (hy.1 ▸ termIndex_lt (fst_mem_subtermClosure he))
      (hy.1 ▸ termIndex_lt (snd_mem_subtermClosure he))).2 _ _).mpr (.inr (.inl ⟨.rfl, .rfl⟩))

/-! ### Termination -/

private theorem congrClosureAux_eq (E : Finset (GTerm × GTerm)) (n : ℕ)
    (uf : Batteries.UnionFind) : congrClosureAux E n uf = (congrStep E)^[n] uf := by
  induction n generalizing uf with
  | zero => rfl
  | succ n ih => rw [congrClosureAux, ih, Function.iterate_succ_apply]

/-- The number of pairs of equivalent nodes below `ufSize E`. -/
private noncomputable def numEquiv (E : Finset (GTerm × GTerm)) (uf : Batteries.UnionFind) :
    ℕ :=
  ((Finset.range (ufSize E) ×ˢ Finset.range (ufSize E)).filter
    (fun p => uf.Equiv p.1 p.2)).card

private theorem numEquiv_le (E : Finset (GTerm × GTerm)) (uf : Batteries.UnionFind) :
    numEquiv E uf ≤ ufSize E * ufSize E := by
  refine (Finset.card_filter_le _ _).trans ?_
  simp

/-- Two structures of size `ufSize E`, the first finer than the second, with as many pairs
of equivalent nodes, have the same classes. -/
private theorem equiv_eq_of_numEquiv {E : Finset (GTerm × GTerm)} {uf uf' : Batteries.UnionFind}
    (hsz : uf.size = ufSize E) (hsz' : uf'.size = ufSize E)
    (hmono : ∀ a b, uf.Equiv a b → uf'.Equiv a b) (hle : numEquiv E uf' ≤ numEquiv E uf) :
    ∀ a b, uf'.Equiv a b ↔ uf.Equiv a b := by
  have hsub : (Finset.range (ufSize E) ×ˢ Finset.range (ufSize E)).filter
      (fun p => uf.Equiv p.1 p.2) ⊆ (Finset.range (ufSize E) ×ˢ Finset.range (ufSize E)).filter
      (fun p => uf'.Equiv p.1 p.2) :=
    fun p hp => by
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hmono _ _ hp.2⟩
  have heq := Finset.eq_of_subset_of_card_le hsub hle
  intro a b
  by_cases hab : a < ufSize E ∧ b < ufSize E
  · have h := congrArg (fun s => (a, b) ∈ s) heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, hab, true_and,
      eq_iff_iff] at h
    exact h.symm
  · have hout : ufSize E ≤ a ∨ ufSize E ≤ b := by omega
    rw [equiv_iff_eq_of_size hsz' hout, equiv_iff_eq_of_size hsz hout]

/-- A structure is stable when one more congruence sweep merges no classes. -/
private def Stable (E : Finset (GTerm × GTerm)) (uf : Batteries.UnionFind) : Prop :=
  ∀ a b, (congrStep E uf).Equiv a b ↔ uf.Equiv a b

/-- After `k` sweeps, either at least `k` pairs of nodes are equivalent or the structure is
stable. -/
private theorem le_numEquiv_or_stable (E : Finset (GTerm × GTerm)) (uf : Batteries.UnionFind)
    (hsz : uf.size = ufSize E) (k : ℕ) :
    ((congrStep E)^[k] uf).size = ufSize E ∧
      (k ≤ numEquiv E ((congrStep E)^[k] uf) ∨ Stable E ((congrStep E)^[k] uf)) := by
  induction k with
  | zero => exact ⟨hsz, .inl (Nat.zero_le _)⟩
  | succ k ih =>
    obtain ⟨hk, ih⟩ := ih
    rw [Function.iterate_succ_apply']
    set u := (congrStep E)^[k] uf
    obtain ⟨hsz', hmono⟩ := congrStep_mono (uf₀ := u) ⟨hk, fun _ _ h => h⟩
    refine ⟨hsz', ?_⟩
    by_cases hst : Stable E u
    · right
      intro a b
      rw [congrStep_congr hsz' hk hst, hst]
    · left
      have hk' := ih.resolve_right hst
      by_contra hlt
      exact hst (equiv_eq_of_numEquiv hk hsz' hmono (by omega))

private theorem congruenceClosureUF_spec (E : Finset (GTerm × GTerm)) :
    (congruenceClosureUF E).size = ufSize E ∧ Stable E (congruenceClosureUF E) := by
  obtain ⟨hsz, h⟩ := le_numEquiv_or_stable E _ (unionEquations_size E)
    (ufSize E * ufSize E + 1)
  rw [congruenceClosureUF, congrClosureAux_eq]
  refine ⟨hsz, h.resolve_left fun hle => ?_⟩
  have := numEquiv_le E ((congrStep E)^[ufSize E * ufSize E + 1] (unionEquations E))
  omega

private theorem sound_congruenceClosureUF (E : Finset (GTerm × GTerm)) :
    Sound E (congruenceClosureUF E) := by
  rw [congruenceClosureUF, congrClosureAux_eq]
  generalize ufSize E * ufSize E + 1 = n
  induction n with
  | zero => exact sound_unionEquations E
  | succ n ih => rw [Function.iterate_succ_apply']; exact sound_congrStep ih

private theorem congruenceClosureUF_equiv_of_mem {E : Finset (GTerm × GTerm)}
    {e : GTerm × GTerm} (he : e ∈ E) :
    (congruenceClosureUF E).Equiv (termIndex E e.1) (termIndex E e.2) := by
  rw [congruenceClosureUF, congrClosureAux_eq]
  generalize ufSize E * ufSize E + 1 = n
  have key : ∀ n, ((congrStep E)^[n] (unionEquations E)).size = ufSize E ∧
      ∀ a b, (unionEquations E).Equiv a b → ((congrStep E)^[n] (unionEquations E)).Equiv a b := by
    intro n
    induction n with
    | zero => exact ⟨unionEquations_size E, fun _ _ h => h⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact congrStep_mono ih
  exact (key n).2 _ _ (unionEquations_equiv he)

/-! ### Completeness -/

/-- The final classes are closed under congruence on `subtermClosure E`. -/
private theorem congruenceClosureUF_congr {E : Finset (GTerm × GTerm)} {s₁ s₂ t₁ t₂ : GTerm}
    (hs : GTerm.app s₁ s₂ ∈ subtermClosure E) (ht : GTerm.app t₁ t₂ ∈ subtermClosure E)
    (h₁ : (congruenceClosureUF E).Equiv (termIndex E s₁) (termIndex E t₁))
    (h₂ : (congruenceClosureUF E).Equiv (termIndex E s₂) (termIndex E t₂)) :
    (congruenceClosureUF E).Equiv (termIndex E (GTerm.app s₁ s₂))
      (termIndex E (GTerm.app t₁ t₂)) := by
  obtain ⟨hsz, hst⟩ := congruenceClosureUF_spec E
  exact (hst _ _).mp (congrStep_merges hsz hs ht ⟨_, _, _, _, rfl, rfl, h₁, h₂⟩)

/-- The interpretation of the constants in the model of the final classes: the root of the
node of a constant of `subtermClosure E`, and `none` otherwise. -/
private noncomputable def modelConst (E : Finset (GTerm × GTerm)) (c : ℕ) : Option ℕ :=
  if GTerm.const c ∈ subtermClosure E then
    some ((congruenceClosureUF E).rootD (termIndex E (GTerm.const c)))
  else none

/-- The interpretation of `app` in the model of the final classes: the root of the node of an
application of `subtermClosure E` whose arguments have the given roots, and `none` if there is
none. -/
private noncomputable def modelApp (E : Finset (GTerm × GTerm)) (x y : Option ℕ) :
    Option ℕ :=
  if h : ∃ p : GTerm × GTerm, GTerm.app p.1 p.2 ∈ subtermClosure E ∧
      x = some ((congruenceClosureUF E).rootD (termIndex E p.1)) ∧
      y = some ((congruenceClosureUF E).rootD (termIndex E p.2)) then
    some ((congruenceClosureUF E).rootD (termIndex E (GTerm.app h.choose.1 h.choose.2)))
  else none

private theorem eval_model {E : Finset (GTerm × GTerm)} {s : GTerm}
    (hs : s ∈ subtermClosure E) :
    GTerm.eval (modelConst E) (modelApp E) s =
      some ((congruenceClosureUF E).rootD (termIndex E s)) := by
  induction s with
  | const c => simp [GTerm.eval, modelConst, hs]
  | app u v ihu ihv =>
    obtain ⟨hu, hv⟩ := mem_subtermClosure_of_app hs
    have hex : ∃ p : GTerm × GTerm, GTerm.app p.1 p.2 ∈ subtermClosure E ∧
        some ((congruenceClosureUF E).rootD (termIndex E u)) =
          some ((congruenceClosureUF E).rootD (termIndex E p.1)) ∧
        some ((congruenceClosureUF E).rootD (termIndex E v)) =
          some ((congruenceClosureUF E).rootD (termIndex E p.2)) :=
      ⟨(u, v), hs, rfl, rfl⟩
    rw [GTerm.eval, ihu hu, ihv hv, modelApp, dite_eq_left_of_eq_true (eq_true hex)]
    obtain ⟨hp, h₁, h₂⟩ := hex.choose_spec
    congr 1
    exact congruenceClosureUF_congr hp hs (Option.some_injective _ h₁).symm
      (Option.some_injective _ h₂).symm

/-- Semantic entailment implies equivalence in the final structure. -/
private theorem equiv_of_entails {E : Finset (GTerm × GTerm)} {s t : GTerm}
    (hs : s ∈ subtermClosure E) (ht : t ∈ subtermClosure E) (h : entails E s t) :
    (congruenceClosureUF E).Equiv (termIndex E s) (termIndex E t) := by
  have := h (Option ℕ) (modelConst E) (modelApp E) fun e he => by
    rw [eval_model (fst_mem_subtermClosure he), eval_model (snd_mem_subtermClosure he)]
    exact congrArg some (congruenceClosureUF_equiv_of_mem he)
  rw [eval_model hs, eval_model ht] at this
  exact Option.some_injective _ this

private theorem entails_of_congClosure {E : Finset (GTerm × GTerm)} {s t : GTerm}
    (h : CongClosure (fun u v => (u, v) ∈ E) s t) : entails E s t :=
  fun _ _ _ hE => congClosure_sound (fun u v huv => hE (u, v) huv) h

/-- **Congruence closure by union-find**: the union-find congruence-closure algorithm
terminates and computes the least congruence containing `E` on the subterms of `E`.

Let `E` be a finite set of equations between ground terms (`GTerm`: binary
application `app` with constants as function symbols, the repository's ground-term
model; an `n`-ary application is a curried nest of `app`, as in the Curry
transformation of Nieuwenhuis and Oliveras, Section 3.1.1, whose Proposition 4 shows
that it preserves entailment) and `S` the finite set of their subterms
(`subtermClosure`). The algorithm starts from singleton classes on `S` (`initUF`),
merges the classes of `s` and `t` for each equation (`unionEquations`), and
repeatedly merges `app`-terms with pairwise equivalent arguments (`congrStep`),
for `ufSize E * ufSize E + 1` sweeps. It terminates: for the result
`congruenceClosureUF`, one more sweep leaves the induced equivalence relation unchanged.
It computes the least
congruence on `S` containing `E`: for `s, t ∈ S`, ending in the same class is
equivalent to the proved congruence closure `CongClosure` (least by
`congClosure_least`), and hence to semantic entailment `E ⊨ s = t` (`entails`).
Here $S$ is the set of subterms of the equation sides.

Source: G. Nelson and D. C. Oppen, "Fast decision procedures based on congruence
closure", Journal of the ACM 27(2):356–364, 1980; R. Nieuwenhuis and A. Oliveras,
"Fast congruence closure and extensions", Information and Computation
205(4):557–580, 2007, Section 2 and Section 3.1.1, Proposition 4; M. Fredrikson, "Deciding
uninterpreted functions (and arrays)", lecture notes for 15-414, Carnegie Mellon
University, 2023, Section 4.1
(read as §4.1, p. L19.10); D. Kroening and O. Strichman, Decision Procedures:
An Algorithmic Point of View, 2nd ed., Springer, 2016. Fredrikson
(<https://www.cs.cmu.edu/~15414/s23/lectures/19-euf.pdf>) describes the subterm merges and
iteration to stability. The Nieuwenhuis–Oliveras section and proposition numbers in this credit
refer only to the authors' preprint of 3 October 2006
(<https://www.cs.upc.edu/~roberto/papers/IC06.pdf>). It defines the least congruence in §2;
§3.1.1 states Proposition 4, relating entailment to currying, without proof.
The explicit sweep count, stability of the resulting union-find relation
and both subterm equivalences for this implementation are proved here. -/
public theorem congruenceClosure_unionFind_correct (E : Finset (GTerm × GTerm)) :
    (∀ a b : ℕ,
      Batteries.UnionFind.Equiv (congrStep E (congruenceClosureUF E)) a b ↔
      Batteries.UnionFind.Equiv (congruenceClosureUF E) a b)
    ∧ (∀ s t : GTerm, s ∈ subtermClosure E → t ∈ subtermClosure E →
      (Batteries.UnionFind.Equiv (congruenceClosureUF E)
        (termIndex E s) (termIndex E t) ↔
        CongClosure (fun u v => (u, v) ∈ E) s t))
    ∧ (∀ s t : GTerm, s ∈ subtermClosure E → t ∈ subtermClosure E →
      (Batteries.UnionFind.Equiv (congruenceClosureUF E)
        (termIndex E s) (termIndex E t) ↔
        entails E s t)) := by
  refine ⟨(congruenceClosureUF_spec E).2, fun s t hs ht => ⟨fun h => ?_, fun h => ?_⟩,
    fun s t hs ht => ⟨fun h => ?_, equiv_of_entails hs ht⟩⟩
  · exact (sound_congruenceClosureUF E).2 s hs t ht h
  · exact equiv_of_entails hs ht (entails_of_congClosure h)
  · exact entails_of_congClosure ((sound_congruenceClosureUF E).2 s hs t ht h)

end Cslib.CongruenceClosureWanted
