/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Foundations.Unification.Basic
public import Mathlib.ModelTheory.Syntax

/-!
# Unification of ranked terms through currying

An arity function assigns each symbol its number of arguments. `RankedTerm arity n`
represents a full term when `n = 0` and a symbol with `n` arguments still missing
otherwise. Each application supplies one full argument. The encoding forgets the
index and uses the binary nodes of `Cslib.Unification.Term`.

The binary Martelli–Montanari algorithm preserves this invariant: decomposition
pairs prefixes of equal remaining arity, and elimination replaces a variable only
by a full term. Thus its result on encoded equations decodes into a ranked
substitution. The binary algorithm's strong most-generality law then gives
factorization through the decoded result, without needing to decode arbitrary
binary substitutions.

`FirstOrderTerms.termEquiv` identifies full spines with Mathlib's first-order terms.
`FirstOrderTerms.unification_through_curried_encoding` assembles the encoding,
substitution and solver results for Mathlib's native syntax.

## Reference

A. Martelli and U. Montanari, *An efficient unification algorithm*, ACM TOPLAS
4(2), 1982, 258–282 (first-order unification and most general unifiers).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Unification

universe u

variable {C : Type u}

/-- An arity-correct application spine. Only full terms may occur as arguments, and variables
are always full. The index is the number of arguments still to supply. -/
inductive RankedTerm (arity : C → ℕ) : ℕ → Type u where
  | var (x : ℕ) : RankedTerm arity 0
  | symbol (f : C) : RankedTerm arity (arity f)
  | app {n : ℕ} (head : RankedTerm arity (n + 1)) (arg : RankedTerm arity 0) : RankedTerm arity n

namespace RankedTerm

variable {arity : C → ℕ}

/-- A ranked substitution assigns a full term to each variable. -/
abbrev Substitution (arity : C → ℕ) := ℕ → RankedTerm arity 0

/-- A finite list of equations between full ranked terms. -/
abbrev System (arity : C → ℕ) := List (RankedTerm arity 0 × RankedTerm arity 0)

/-- Apply a spine to precisely the number of full arguments it still needs, in order. -/
def applyArgs : {n : ℕ} → RankedTerm arity n → (Fin n → RankedTerm arity 0) → RankedTerm arity 0
  | 0, head, _ => head
  | n + 1, head, args => (head.app (args 0)).applyArgs fun i : Fin n ↦ args i.succ

/-- Encode a spine as a left-associated binary tree over the same symbols and variables. -/
def encode : {n : ℕ} → RankedTerm arity n → Term C
  | _, .var x => .var x
  | _, .symbol f => .const f
  | _, .app head arg => .node head.encode arg.encode

/-- Apply a ranked substitution to the variables of a spine without changing its index. -/
def subst (s : Substitution arity) : {n : ℕ} → RankedTerm arity n → RankedTerm arity n
  | _, .var x => s x
  | _, .symbol f => .symbol f
  | _, .app head arg => .app (head.subst s) (arg.subst s)

/-- Encode a ranked substitution pointwise. -/
def encodeSubst (s : Substitution arity) : Subst C := fun x ↦ (s x).encode

/-- Currying commutes with applying a ranked substitution, even to a partial spine. -/
theorem encode_subst {n : ℕ} (t : RankedTerm arity n) (s : Substitution arity) :
    (t.subst s).encode = t.encode.subst (encodeSubst s) := by
  induction t with
  | var x => rfl
  | symbol f => rfl
  | app head arg ihHead ihArg => simp [subst, encode, ihHead, ihArg]

/-- The remaining arity of an encoded spine. An application requires a head with at least one
missing argument and an argument with no missing arguments. Malformed terms return `none`. -/
def remainingArity (arity : C → ℕ) : Term C → Option ℕ
  | .var _ => some 0
  | .const f => some (arity f)
  | .node l r =>
    match remainingArity arity l, remainingArity arity r with
    | some (n + 1), some 0 => some n
    | _, _ => none

/-- A well-formed binary application has a head of one higher remaining arity and a full
argument. -/
theorem remainingArity_node_iff {l r : Term C} {n : ℕ} :
    remainingArity arity (.node l r) = some n ↔
      remainingArity arity l = some (n + 1) ∧ remainingArity arity r = some 0 := by
  cases hl : remainingArity arity l with
  | none => simp [remainingArity, hl]
  | some k =>
    cases k with
    | zero => simp [remainingArity, hl]
    | succ k =>
      cases hr : remainingArity arity r with
      | none => simp [remainingArity, hl, hr]
      | some j => cases j <;> simp [remainingArity, hl, hr]

/-- Encoding preserves the remaining arity of a spine. -/
@[simp] theorem remainingArity_encode {n : ℕ} (t : RankedTerm arity n) :
    remainingArity arity t.encode = some n := by
  induction t with
  | var x => rfl
  | symbol f => rfl
  | app head arg ihHead ihArg => exact remainingArity_node_iff.mpr ⟨ihHead, ihArg⟩

/-- Decode an arity-correct binary spine at its unique remaining arity. -/
def decode (arity : C → ℕ) {n : ℕ} (t : Term C) (h : remainingArity arity t = some n) :
    RankedTerm arity n :=
  match t with
  | .var x => by
    have hn : 0 = n := Option.some.inj h
    subst n
    exact .var x
  | .const f => by
    have hn : arity f = n := Option.some.inj h
    subst n
    exact .symbol f
  | .node l r =>
    let h' := remainingArity_node_iff.mp h
    .app (decode arity l h'.1) (decode arity r h'.2)

/-- Each decoded spine encodes to the original binary tree. -/
@[simp] theorem encode_decode {n : ℕ} (t : Term C) (h : remainingArity arity t = some n) :
    (decode arity t h).encode = t := by
  induction t generalizing n with
  | var x =>
    have hn : 0 = n := Option.some.inj h
    subst n
    rfl
  | const f =>
    have hn : arity f = n := Option.some.inj h
    subst n
    rfl
  | node l r ihl ihr => rw [decode, encode, ihl, ihr]

/-- Decoding an encoded spine recovers the original ranked syntax. -/
@[simp] theorem decode_encode {n : ℕ} (t : RankedTerm arity n) :
    decode arity t.encode (remainingArity_encode t) = t := by
  induction t with
  | var x => rfl
  | symbol f => rfl
  | app head arg ihHead ihArg => simp only [encode, decode, ihHead, ihArg]

/-- The binary encoding is injective at each remaining arity, in particular on full terms. -/
theorem encode_injective {n : ℕ} : Function.Injective (@encode C arity n) := by
  intro s t h
  let f (u : Term C) : Option (RankedTerm arity n) :=
    if hu : remainingArity arity u = some n then some (decode arity u hu) else none
  have hf (a : RankedTerm arity n) : f a.encode = some a := by simp [f]
  exact Option.some.inj ((hf s).symm.trans ((congrArg f h).trans (hf t)))

/-- A binary substitution whose images are full preserves the arity of every well-formed spine. -/
theorem remainingArity_subst {s : Subst C} (hs : ∀ x, remainingArity arity (s x) = some 0)
    {n : ℕ} {t : Term C} (ht : remainingArity arity t = some n) :
    remainingArity arity (t.subst s) = some n := by
  induction t generalizing n with
  | var x => simpa [remainingArity, ← Option.some.inj ht] using hs x
  | const f => exact ht
  | node l r ihl ihr =>
    obtain ⟨hl, hr⟩ := remainingArity_node_iff.mp ht
    exact remainingArity_node_iff.mpr ⟨ihl hl, ihr hr⟩

/-- Encode both sides of every equation in a ranked system. -/
def encodeSystem (E : System arity) : Equations C :=
  E.map fun e ↦ (e.1.encode, e.2.encode)

/-- A ranked substitution unifies a system if its two substituted sides agree in each equation. -/
def Solves (s : Substitution arity) (E : System arity) : Prop :=
  ∀ e ∈ E, e.1.subst s = e.2.subst s

/-- A ranked substitution solves a system exactly when its pointwise encoding unifies the
encoded equations. -/
theorem solves_iff_unifies (s : Substitution arity) (E : System arity) :
    Solves s E ↔ Unifies (encodeSubst s) (encodeSystem E) := by
  constructor
  · intro h e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    simpa only [encode_subst] using congrArg encode (h f hf)
  · intro h e he
    apply encode_injective
    simpa only [encode_subst] using h (e.1.encode, e.2.encode) (List.mem_map.mpr ⟨e, he, rfl⟩)

/-- The invariant on a binary equation list: every equation pairs two well-formed spines with
the same remaining arity. Its rank may vary from one equation to the next. -/
def ArityCompatible (arity : C → ℕ) (E : Equations C) : Prop :=
  ∀ e ∈ E, ∃ n, remainingArity arity e.1 = some n ∧ remainingArity arity e.2 = some n

private theorem arityCompatible_cons {e : Term C × Term C} {E : Equations C} :
    ArityCompatible arity (e :: E) ↔
      (∃ n, remainingArity arity e.1 = some n ∧ remainingArity arity e.2 = some n) ∧
        ArityCompatible arity E := by
  simp [ArityCompatible, List.mem_cons, forall_eq_or_imp]

/-- Encoded equations pair full spines, so their two remaining arities are always zero. -/
theorem arityCompatible_encodeSystem (E : System arity) :
    ArityCompatible arity (encodeSystem E) := by
  intro e he
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp he
  exact ⟨0, remainingArity_encode f.1, remainingArity_encode f.2⟩

private theorem arityCompatible_substEqs {s : Subst C}
    (hs : ∀ x, remainingArity arity (s x) = some 0)
    {E : Equations C} (hE : ArityCompatible arity E) :
    ArityCompatible arity (substEqs s E) := by
  intro e he
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
  obtain ⟨n, hl, hr⟩ := hE f hf
  exact ⟨n, remainingArity_subst hs hl, remainingArity_subst hs hr⟩

private theorem remainingArity_single_comp [DecidableEq C] {x : ℕ} {t : Term C}
    {E : Equations C} {s : Subst C}
    (ht : remainingArity arity t = some 0) (hE : ArityCompatible arity E)
    (ih : ArityCompatible arity (substEqs (Subst.single x t) E) →
      ∀ s₀, unify (substEqs (Subst.single x t) E) = some s₀ →
        ∀ y, remainingArity arity (s₀ y) = some 0)
    (h : (unify (substEqs (Subst.single x t) E)).map
      (fun s₀ ↦ Subst.comp (Subst.single x t) s₀) = some s) :
    ∀ y, remainingArity arity (s y) = some 0 := by
  have hsingle (y : ℕ) : remainingArity arity (Subst.single x t y) = some 0 := by
    by_cases hy : y = x <;> simp [Subst.single, hy, remainingArity, ht]
  obtain ⟨s₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp h
  intro y
  exact remainingArity_subst (ih (arityCompatible_substEqs hsingle hE) s₀ h₀) (hsingle y)

variable [DecidableEq C]

/-- Martelli–Montanari preserves arities: on arity-compatible equations, every returned binding
is a full term. This also covers variables not occurring in the original equations. -/
theorem remainingArity_unify (E : Equations C) (hE : ArityCompatible arity E)
    (s : Subst C) (hs : unify E = some s) : ∀ x, remainingArity arity (s x) = some 0 := by
  revert hE s hs
  induction E using unify.induct with
  | case1 =>
    intro _ s hs
    rw [unify] at hs
    cases hs
    intro x
    rfl
  | case2 y E ih =>
    intro hE s hs
    rw [unify] at hs
    simp only [↓reduceIte] at hs
    exact ih (arityCompatible_cons.mp hE).2 s hs
  | case3 x y E hxy ih =>
    intro hE s hs
    rw [unify] at hs
    simp only [hxy, ↓reduceIte] at hs
    exact remainingArity_single_comp (arity := arity) rfl (arityCompatible_cons.mp hE).2 ih hs
  | case4 x t E ht hx =>
    intro _ s hs
    rw [unify] at hs
    · simp [hx] at hs
    · exact ht
  | case5 x t E ht hx ih =>
    intro hE s hs
    rw [unify] at hs
    · simp only [hx, ↓reduceIte] at hs
      obtain ⟨⟨n, hn, ht'⟩, hTail⟩ := arityCompatible_cons.mp hE
      have hr : remainingArity arity t = some 0 := ht'.trans hn.symm
      exact remainingArity_single_comp hr hTail ih hs
    · exact ht
  | case6 t x E ht hx =>
    intro _ s hs
    rw [unify] at hs
    · simp [hx] at hs
    · exact ht
  | case7 t x E ht hx ih =>
    intro hE s hs
    rw [unify] at hs
    · simp only [hx, ↓reduceIte] at hs
      obtain ⟨⟨n, ht', hn⟩, hTail⟩ := arityCompatible_cons.mp hE
      have hr : remainingArity arity t = some 0 := ht'.trans hn.symm
      exact remainingArity_single_comp hr hTail ih hs
    · exact ht
  | case8 d E ih =>
    intro hE s hs
    rw [unify] at hs
    simp only [↓reduceIte] at hs
    exact ih (arityCompatible_cons.mp hE).2 s hs
  | case9 c d E hcd =>
    intro _ s hs
    rw [unify] at hs
    simp [hcd] at hs
  | case10 l₁ r₁ l₂ r₂ E ih =>
    intro hE s hs
    rw [unify] at hs
    obtain ⟨⟨n, h₁, h₂⟩, hTail⟩ := arityCompatible_cons.mp hE
    obtain ⟨hl₁, hr₁⟩ := remainingArity_node_iff.mp h₁
    obtain ⟨hl₂, hr₂⟩ := remainingArity_node_iff.mp h₂
    exact ih (arityCompatible_cons.mpr ⟨⟨n + 1, hl₁, hl₂⟩,
      arityCompatible_cons.mpr ⟨⟨0, hr₁, hr₂⟩, hTail⟩⟩) s hs
  | case11 c l r E =>
    intro _ s hs
    rw [unify] at hs
    cases hs
  | case12 l r c E =>
    intro _ s hs
    rw [unify] at hs
    cases hs

/-- A successful run on encoded equations decodes to a ranked most general unifier. In fact
each ranked solution factors through the decoded substitution by itself, at every variable. -/
theorem exists_solved_of_unify_encodeSystem {E : System arity} {s : Subst C}
    (h : unify (encodeSystem E) = some s) :
    ∃ τ : Substitution arity, encodeSubst τ = s ∧ Solves τ E ∧
      ∀ σ : Substitution arity, Solves σ E → ∀ x, σ x = (τ x).subst σ := by
  let τ : Substitution arity := fun x ↦
    decode arity (s x) (remainingArity_unify _ (arityCompatible_encodeSystem E) s h x)
  have ht : encodeSubst τ = s := funext fun x ↦ encode_decode _ _
  refine ⟨τ, ht, (solves_iff_unifies τ E).mpr (ht ▸?_), ?_⟩
  · exact unifies_unify h
  · intro σ hσ x
    have heq := congrFun (unify_eq_some_comp h ((solves_iff_unifies σ E).mp hσ)) x
    rw [← ht] at heq
    change (σ x).encode = (τ x).encode.subst (encodeSubst σ) at heq
    exact encode_injective (heq.trans (encode_subst (τ x) σ).symm)

/-- Binary unification of the encoded system fails exactly when there is no ranked solution. -/
theorem unify_encodeSystem_eq_none_iff (E : System arity) :
    unify (encodeSystem E) = none ↔ ∀ s : Substitution arity, ¬ Solves s E := by
  constructor
  · intro h s hs
    exact unify_eq_none_iff.mp h _ ((solves_iff_unifies s E).mp hs)
  · intro h
    cases hs : unify (encodeSystem E) with
    | none => rfl
    | some s =>
      obtain ⟨τ, _, hτ, _⟩ := exists_solved_of_unify_encodeSystem hs
      exact (h τ hτ).elim

end RankedTerm

namespace FirstOrderTerms

open FirstOrder

universe v

variable {L : Language.{u, v}}

/-- Function symbols tagged with their arities. Relation symbols are not part of a term. -/
abbrev Symbol (L : Language.{u, v}) := Σ n, L.Functions n

/-- An arity-indexed application spine over the function symbols of `L`. -/
abbrev Spine (L : Language.{u, v}) (n : ℕ) :=
  RankedTerm (fun f : Symbol L ↦ f.1) n

/-- View a Mathlib first-order term as a full spine, applying each symbol to its arguments
from left to right. -/
def ofTerm : L.Term ℕ → Spine L 0
  | .var x => .var x
  | .func f args => (RankedTerm.symbol (arity := fun g : Symbol L ↦ g.1) ⟨_, f⟩).applyArgs
      fun i ↦ ofTerm (args i)

/-- Complete a spine with Mathlib terms in its remaining argument slots. -/
def complete : {n : ℕ} → Spine L n → (Fin n → L.Term ℕ) → L.Term ℕ
  | _, .var x, _ => .var x
  | _, .symbol f, args => .func f.2 args
  | _, .app head arg, args => complete head (Fin.cons (complete arg Fin.elim0) args)

private theorem complete_applyArgs {n : ℕ} (t : Spine L n) (args : Fin n → Spine L 0) :
    complete (t.applyArgs args) Fin.elim0 = complete t (fun i ↦ complete (args i) Fin.elim0) := by
  induction n with
  | zero =>
    change complete t Fin.elim0 = complete t _
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    change complete ((t.app (args 0)).applyArgs (fun i ↦ args i.succ)) Fin.elim0 = _
    rw [ih]
    change complete t (Fin.cons (complete (args 0) Fin.elim0)
      (fun i ↦ complete (args i.succ) Fin.elim0)) = _
    congr 1
    funext i
    exact Fin.cases (by simp) (fun i ↦ by simp) i

/-- Completing the full spine of a first-order term recovers the original term. -/
theorem complete_ofTerm (t : L.Term ℕ) : complete (ofTerm t) Fin.elim0 = t := by
  induction t with
  | var x => rfl
  | func f args ih =>
    simp only [ofTerm, complete_applyArgs, complete, ih]

/-- The spine of a completed term is obtained by applying the same arguments to the spine. -/
theorem ofTerm_complete {n : ℕ} (t : Spine L n) (args : Fin n → L.Term ℕ) :
    ofTerm (complete t args) = t.applyArgs (fun i ↦ ofTerm (args i)) := by
  induction t with
  | var x => rfl
  | symbol f => cases f; rfl
  | @app n head arg ihHead ihArg =>
    rw [complete, ihHead]
    let a : Fin (n + 1) → L.Term ℕ := Fin.cons (complete arg Fin.elim0) args
    have h : (fun i ↦ ofTerm (a i)) = Fin.cons arg (fun i ↦ ofTerm (args i)) := by
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa only [a, Fin.cons_zero, RankedTerm.applyArgs] using ihArg Fin.elim0
      · simp only [a, Fin.cons_succ]
    change head.applyArgs (fun i ↦ ofTerm (a i)) = _
    rw [h]
    simp only [RankedTerm.applyArgs, Fin.cons_zero, Fin.cons_succ]

/-- The full spines and Mathlib's first-order terms on the same function symbols are equivalent. -/
def termEquiv (L : Language.{u, v}) : L.Term ℕ ≃ Spine L 0 where
  toFun := ofTerm
  invFun t := complete t Fin.elim0
  left_inv := complete_ofTerm
  right_inv t := by
    exact ofTerm_complete t Fin.elim0

private theorem applyArgs_subst {n : ℕ} (t : Spine L n) (args : Fin n → Spine L 0)
    (s : RankedTerm.Substitution (fun f : Symbol L ↦ f.1)) :
    (t.applyArgs args).subst s = (t.subst s).applyArgs (fun i ↦ (args i).subst s) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [RankedTerm.applyArgs, ih, RankedTerm.subst]

/-- The conversion from Mathlib terms commutes with simultaneous substitution. -/
theorem ofTerm_subst (t : L.Term ℕ) (s : ℕ → L.Term ℕ) :
    ofTerm (t.subst s) = (ofTerm t).subst (ofTerm ∘ s) := by
  induction t with
  | var x => rfl
  | func f args ih =>
    simp only [FirstOrder.Language.Term.subst, ofTerm, applyArgs_subst, RankedTerm.subst, ih]

/-- The left-associated binary encoding of a Mathlib first-order term. -/
def encode (t : L.Term ℕ) : Term (Symbol L) := (ofTerm t).encode

/-- A simultaneous substitution on Mathlib first-order terms. -/
abbrev Substitution (L : Language.{u, v}) := ℕ → L.Term ℕ

/-- A finite list of equations between Mathlib first-order terms. -/
abbrev System (L : Language.{u, v}) := List (L.Term ℕ × L.Term ℕ)

/-- Encode every value of a first-order substitution as a binary term. -/
def encodeSubst (s : Substitution L) : Subst (Symbol L) := encode ∘ s

/-- View the two sides of each first-order equation as ranked spines. -/
def spineSystem (E : System L) : RankedTerm.System (fun f : Symbol L ↦ f.1) :=
  E.map fun e ↦ (ofTerm e.1, ofTerm e.2)

/-- Encode both sides of every equation in a first-order system. -/
def encodeSystem (E : System L) : Equations (Symbol L) :=
  RankedTerm.encodeSystem (spineSystem E)

/-- A simultaneous substitution solves the equations when it makes both sides agree. -/
def Solves (s : Substitution L) (E : System L) : Prop :=
  ∀ e ∈ E, e.1.subst s = e.2.subst s

/-- The left-associated binary encoding of Mathlib first-order terms is injective. -/
theorem encode_injective : Function.Injective (@encode L) :=
  RankedTerm.encode_injective.comp (termEquiv L).injective

/-- The binary encoding commutes with Mathlib's simultaneous term substitution. -/
theorem encode_subst (t : L.Term ℕ) (s : Substitution L) :
    encode (t.subst s) = (encode t).subst (encodeSubst s) := by
  rw [encode, ofTerm_subst, RankedTerm.encode_subst]
  rfl

private theorem solves_spine_iff (s : Substitution L) (E : System L) :
    RankedTerm.Solves (ofTerm ∘ s) (spineSystem E) ↔ Solves s E := by
  constructor
  · intro h e he
    apply (termEquiv L).injective
    change ofTerm (e.1.subst s) = ofTerm (e.2.subst s)
    rw [ofTerm_subst, ofTerm_subst]
    exact h (ofTerm e.1, ofTerm e.2) (List.mem_map.mpr ⟨e, he, rfl⟩)
  · intro h e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    simpa only [ofTerm_subst] using congrArg ofTerm (h f hf)

/-- A first-order substitution solves the original system exactly when its encoding unifies the
encoded system. Arbitrary binary substitutions are not assumed to preserve full terms. -/
theorem solves_iff_unifies (s : Substitution L) (E : System L) :
    Solves s E ↔ Unifies (encodeSubst s) (encodeSystem E) :=
  (solves_spine_iff s E).symm.trans (RankedTerm.solves_iff_unifies _ _)

variable [∀ n, DecidableEq (L.Functions n)]

/-- A successful binary run on the encoded system decodes to a most general first-order unifier;
every first-order solution factors through it by itself, at every variable. -/
theorem exists_solved_of_unify_encodeSystem {E : System L} {θ : Subst (Symbol L)}
    (h : unify (encodeSystem E) = some θ) :
    ∃ τ : Substitution L, encodeSubst τ = θ ∧ Solves τ E ∧
      ∀ σ : Substitution L, Solves σ E → ∀ x, σ x = (τ x).subst σ := by
  obtain ⟨t, ht, hsol, hgen⟩ := RankedTerm.exists_solved_of_unify_encodeSystem h
  let τ : Substitution L := (termEquiv L).symm ∘ t
  have hτ : ofTerm ∘ τ = t := funext fun x ↦ (termEquiv L).apply_symm_apply (t x)
  refine ⟨τ, ?_, (solves_spine_iff τ E).mp (hτ.symm ▸ hsol), ?_⟩
  · change RankedTerm.encodeSubst (ofTerm ∘ τ) = θ
    rw [hτ, ht]
  · intro σ hσ x
    apply (termEquiv L).injective
    change ofTerm (σ x) = ofTerm ((τ x).subst σ)
    rw [ofTerm_subst, show ofTerm (τ x) = t x from congrFun hτ x]
    exact hgen (ofTerm ∘ σ) ((solves_spine_iff σ E).mpr hσ) x

/-- Currying transports unification for Mathlib first-order terms to binary terms:

1. The encoding is injective and commutes with substitutions.
2. A substitution solves first-order equations exactly when its pointwise encoding unifies
   the equations' encodings.
3. Every successful binary run decodes to a most general first-order unifier, and on failure
   the first-order equations have no unifier.

The successful-run clause identifies the decoded substitution on all variables and uses
absorption by any solution as the factorization witness. -/
theorem unification_through_curried_encoding :
    (Function.Injective (@encode L) ∧
      ∀ (t : L.Term ℕ) (σ : Substitution L),
        encode (t.subst σ) = (encode t).subst (encodeSubst σ)) ∧
    (∀ (σ : Substitution L) (E : System L), Solves σ E ↔
      Unifies (encodeSubst σ) (encodeSystem E)) ∧
    ∀ E : System L,
      (∀ θ : Subst (Symbol L), unify (encodeSystem E) = some θ →
        ∃ τ : Substitution L, encodeSubst τ = θ ∧ Solves τ E ∧
          ∀ σ : Substitution L, Solves σ E → ∀ x, σ x = (τ x).subst σ) ∧
      (unify (encodeSystem E) = none → ∀ σ : Substitution L, ¬ Solves σ E) := by
  refine ⟨⟨encode_injective, encode_subst⟩, solves_iff_unifies, fun E ↦ ⟨?_, ?_⟩⟩
  · exact fun _ h ↦ exists_solved_of_unify_encodeSystem h
  · intro h σ hσ
    exact unify_eq_none_iff.mp h _ ((solves_iff_unifies σ E).mp hσ)

end FirstOrderTerms

end Cslib.Unification
