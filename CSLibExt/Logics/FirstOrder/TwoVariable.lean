/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Defs.Unbundled
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.RelClasses

/-!
# Two-variable first-order logic with counting

The only variable names are `x` and `y`. Binding either name replaces that entry of the
assignment within the body, so quantification can reuse names without introducing a third
one. The signature has unary and binary relations and equality, but no functions or constants.
The fragment without counting quantifiers is FO²; the full syntax is C².

Counting uses `Set.encard`, so an infinite fiber satisfies every finite lower bound and no
finite upper bound or exact count. Distinguished binary symbols constrain the interpretations,
not the grammar. Successors here are successors of strict linear orders, not successor relations
induced by a total preorder. We define satisfiability and finite satisfiability, not decision
procedures or complexity bounds.

## References

* W. Charatonik and P. Witkowski,
  [Two-variable logic with counting and a linear order](https://arxiv.org/abs/1604.06038v2), §§1–2.
* T. Schwentick and T. Zeume,
  [Two-variable logic with two order relations](https://arxiv.org/abs/1110.1439v3), §§1–2.
-/

@[expose] public section

open scoped ENat

namespace Cslib.Logic.TwoVariable

universe u v w

/-- The two names available to both free and bound occurrences. -/
inductive Variable
  /-- The first variable name. -/
  | x
  /-- The second variable name. -/
  | y
  deriving DecidableEq

/-- Comparison of the size of a fiber with a prescribed natural number. -/
inductive CountComparison
  /-- An upper bound, including equality. -/
  | atMost
  /-- A lower bound, including equality. -/
  | atLeast
  /-- An exact cardinality. -/
  | exactly

/-- Interpret a finite counting bound on a possibly infinite cardinality. -/
def CountComparison.Holds (c : CountComparison) (k : ℕ) (n : ℕ∞) : Prop :=
  match c with
  | .atMost => n ≤ k
  | .atLeast => (k : ℕ∞) ≤ n
  | .exactly => n = k

/-- Formulas of C² over unary symbols `U` and binary symbols `B`. -/
inductive Formula (U : Type u) (B : Type v)
  /-- Falsity. -/
  | falsum
  /-- Equality of variables. -/
  | equal (a b : Variable)
  /-- A unary relation applied to a variable. -/
  | unary (r : U) (a : Variable)
  /-- A binary relation applied to two variables, which may be the same name. -/
  | binary (r : B) (a b : Variable)
  /-- Implication; other Boolean connectives can be defined from implication and falsity. -/
  | imp (p q : Formula U B)
  /-- Universal quantification, which binds the named variable in the body. -/
  | all (a : Variable) (p : Formula U B)
  /-- Existential quantification, which binds the named variable in the body. -/
  | ex (a : Variable) (p : Formula U B)
  /-- Quantify over the number of elements satisfying the body with the named variable rebound. -/
  | count (c : CountComparison) (k : ℕ) (a : Variable) (p : Formula U B)

variable {U : Type u} {B : Type v} {D : Type w}

namespace Formula

/-- FO² is the fragment whose formulas use no counting quantifier. -/
def IsCountingFree : Formula U B → Prop
  | .falsum | .equal .. | .unary .. | .binary .. => True
  | .imp p q => p.IsCountingFree ∧ q.IsCountingFree
  | .all _ p | .ex _ p => p.IsCountingFree
  | .count .. => False

/-- The set of names with a free occurrence, accounting for shadowing by quantifiers. -/
def freeVars : Formula U B → Finset Variable
  | .falsum => ∅
  | .equal a b | .binary _ a b => {a, b}
  | .unary _ a => {a}
  | .imp p q => p.freeVars ∪ q.freeVars
  | .all a p | .ex a p | .count _ _ a p => p.freeVars.erase a

end Formula

/-- An interpretation of the unary and binary symbols on a nonempty domain. -/
structure Model (U : Type u) (B : Type v) (D : Type w) where
  /-- First-order structures have nonempty domains. -/
  domain_nonempty : Nonempty D
  /-- Interpret each unary symbol as a predicate. -/
  unary : U → D → Prop
  /-- Interpret each binary symbol as a relation. -/
  binary : B → D → D → Prop

/-- Transport an interpretation along a change of domain, leaving the signature fixed. -/
def Model.transport {D' : Type*} (M : Model U B D) (e : D ≃ D') : Model U B D' where
  domain_nonempty := M.domain_nonempty.map e
  unary r d := M.unary r (e.symm d)
  binary r d₁ d₂ := M.binary r (e.symm d₁) (e.symm d₂)

@[simp] theorem Model.transport_symm {D' : Type*} (M : Model U B D) (e : D ≃ D') :
    (M.transport e).transport e.symm = M := by
  cases M
  simp [transport]

namespace Formula

/-- Evaluate a formula under a variable assignment. Counting is over domain elements, not
assignments to both variables, and the other variable keeps its prior value. -/
def Realize (M : Model U B D) : Formula U B → (Variable → D) → Prop
  | .falsum, _ => False
  | .equal a b, σ => σ a = σ b
  | .unary r a, σ => M.unary r (σ a)
  | .binary r a b, σ => M.binary r (σ a) (σ b)
  | .imp p q, σ => p.Realize M σ → q.Realize M σ
  | .all a p, σ => ∀ d : D, p.Realize M (Function.update σ a d)
  | .ex a p, σ => ∃ d : D, p.Realize M (Function.update σ a d)
  | .count c k a p, σ => c.Holds k {d : D | p.Realize M (Function.update σ a d)}.encard

private theorem agree_update {a : Variable} {p : Formula U B} {σ τ : Variable → D}
    (h : ∀ z ∈ p.freeVars.erase a, σ z = τ z) (d : D) :
    ∀ z ∈ p.freeVars, Function.update σ a d z = Function.update τ a d z := by
  intro z hz
  by_cases e : z = a
  · subst z
    simp
  · simpa only [Function.update_of_ne e] using h z (Finset.mem_erase.mpr ⟨e, hz⟩)

/-- Formula truth only depends on the values assigned to its free variables. -/
theorem realize_congr (M : Model U B D) (p : Formula U B) {σ τ : Variable → D}
    (h : ∀ z ∈ p.freeVars, σ z = τ z) : p.Realize M σ ↔ p.Realize M τ := by
  induction p generalizing σ τ with
  | falsum => rfl
  | equal a b =>
    simp only [Realize, h a (by simp [freeVars]), h b (by simp [freeVars])]
  | unary r a => simp only [Realize, h a (by simp [freeVars])]
  | binary r a b =>
    simp only [Realize, h a (by simp [freeVars]), h b (by simp [freeVars])]
  | imp p q ihp ihq =>
    simp only [Realize, ihp (fun z hz => h z (Finset.mem_union_left _ hz)),
      ihq (fun z hz => h z (Finset.mem_union_right _ hz))]
  | all a p ih =>
    exact forall_congr' fun d => ih (agree_update h d)
  | ex a p ih =>
    exact exists_congr fun d => ih (agree_update h d)
  | count c k a p ih =>
    simp only [Realize]
    have e : {d : D | p.Realize M (Function.update σ a d)} =
        {d : D | p.Realize M (Function.update τ a d)} :=
      Set.ext fun d => ih (agree_update h d)
    rw [e]

private theorem comp_update {D' : Type*} (e : D ≃ D') (σ : Variable → D')
    (a : Variable) (d : D') :
    e.symm ∘ Function.update σ a d = Function.update (e.symm ∘ σ) a (e.symm d) := by
  funext z
  by_cases hz : z = a
  · subst z
    simp
  · simp [Function.update_of_ne hz]

/-- Changing the domain by an equivalence preserves truth, including the size of each fiber. -/
theorem realize_transport {D' : Type*} (M : Model U B D) (e : D ≃ D') (p : Formula U B)
    (σ : Variable → D') : p.Realize (M.transport e) σ ↔ p.Realize M (e.symm ∘ σ) := by
  induction p generalizing σ with
  | falsum => rfl
  | equal a b => exact e.symm.injective.eq_iff.symm
  | unary _ _ | binary _ _ _ => rfl
  | imp p q ihp ihq => simp only [Realize, ihp, ihq]
  | all a p ih =>
    simp only [Realize, ih, comp_update]
    exact e.symm.forall_congr fun _ => Iff.rfl
  | ex a p ih =>
    simp only [Realize, ih, comp_update]
    exact e.symm.exists_congr fun _ => Iff.rfl
  | count c k a p ih =>
    simp only [Realize]
    have h : {d : D' | p.Realize (M.transport e) (Function.update σ a d)} =
        e.symm ⁻¹' {d : D | p.Realize M (Function.update (e.symm ∘ σ) a d)} := by
      ext d
      exact (ih _).trans (by rw [comp_update]; rfl)
    rw [h, Set.encard_preimage_of_bijective e.symm.bijective]

end Formula

/-- A C² formula with no free variables. -/
structure Sentence (U : Type u) (B : Type v) where
  /-- The underlying formula. -/
  formula : Formula U B
  /-- All variable occurrences are bound. -/
  closed : formula.freeVars = ∅

/-- An FO² formula is a C² formula that does not use counting. -/
abbrev FO2Formula (U : Type u) (B : Type v) := {p : Formula U B // p.IsCountingFree}

/-- An FO² sentence is a closed C² formula that does not use counting. -/
abbrev FO2Sentence (U : Type u) (B : Type v) := {p : Sentence U B // p.formula.IsCountingFree}

/-- Realization of a sentence; the assignment is irrelevant by `Formula.realize_congr`. -/
def Sentence.Realize (M : Model U B D) (p : Sentence U B) : Prop :=
  ∀ σ, p.formula.Realize M σ

/-- A particular assignment suffices to evaluate a closed sentence. -/
theorem Sentence.realize_iff (M : Model U B D) (p : Sentence U B) (σ : Variable → D) :
    p.Realize M ↔ p.formula.Realize M σ := by
  refine ⟨fun h => h σ, fun h τ => ?_⟩
  apply (p.formula.realize_congr M ?_).mp h
  simp [p.closed]

/-- Transporting a model along a domain equivalence preserves the truth of a closed sentence. -/
theorem Sentence.realize_transport {D' : Type*} (M : Model U B D) (e : D ≃ D')
    (p : Sentence U B) : p.Realize (M.transport e) ↔ p.Realize M := by
  constructor
  · intro h σ
    have h' := (p.formula.realize_transport M e (e ∘ σ)).mp (h (e ∘ σ))
    simpa [Function.comp_def] using h'
  · intro h σ
    exact (p.formula.realize_transport M e σ).mpr (h (e.symm ∘ σ))

/-- `IsSuccessorOf r lt` says that `r` is the immediate-successor relation of `lt`. -/
def IsSuccessorOf (r lt : D → D → Prop) : Prop :=
  ∀ a b, r a b ↔ lt a b ∧ ¬ ∃ c, lt a c ∧ lt c b

/-- Immediate successors are preserved by relabeling the domain. -/
theorem IsSuccessorOf.transport {D' : Type*} {r lt : D → D → Prop} (h : IsSuccessorOf r lt)
    (e : D ≃ D') : IsSuccessorOf (InvImage r e.symm) (InvImage lt e.symm) := by
  intro a b
  change r (e.symm a) (e.symm b) ↔ lt (e.symm a) (e.symm b) ∧
    ¬ ∃ c, lt (e.symm a) (e.symm c) ∧ lt (e.symm c) (e.symm b)
  have hmid : (∃ c : D', lt (e.symm a) (e.symm c) ∧ lt (e.symm c) (e.symm b)) ↔
      (∃ c : D, lt (e.symm a) c ∧ lt c (e.symm b)) :=
    e.symm.exists_congr fun _ => Iff.rfl
  rw [hmid]
  exact h _ _

/-- Prescribed interpretations of binary relation symbols. A successor may be paired
with a named strict order; an otherwise unmentioned order can also witness a successor. -/
inductive BinaryRole (B : Type v)
  /-- No restriction. -/
  | arbitrary
  /-- A strict linear order. -/
  | strictOrder
  /-- A non-strict linear order. -/
  | linearOrder
  /-- A reflexive, transitive and total relation that need not be antisymmetric. -/
  | totalPreorder
  /-- The successor of some strict linear order on the domain. -/
  | successor
  /-- The successor of another binary symbol, which must be declared a strict order. -/
  | successorOf (s : B)

/-- Specify the distinguished symbols and optional bounds on the numbers of unary and
additional binary symbols. `none` imposes no bound. -/
structure Vocabulary (B : Type v) where
  /-- Assign each binary symbol its prescribed role. -/
  role : B → BinaryRole B
  /-- A named order witnessing a successor must itself be a distinguished strict order. -/
  successorOf_strict : ∀ s t, role s = .successorOf t → role t = .strictOrder
  /-- A bound on the number of unary symbols. -/
  unaryBound : Option ℕ := none
  /-- A bound on the number of binary symbols with no prescribed role. -/
  binaryBound : Option ℕ := none

/-- The signature meets the vocabulary bounds. Distinguished binary symbols do not count
 toward the bound on additional binary symbols. -/
def Vocabulary.AllowsSignature (K : Vocabulary B) (U : Type u) : Prop :=
  (∀ k, K.unaryBound = some k → ENat.card U ≤ k) ∧
  (∀ k, K.binaryBound = some k → {s | K.role s = .arbitrary}.encard ≤ k)

/-- A model obeys all prescriptions for its distinguished binary symbols. -/
def Model.Obeys (M : Model U B D) (K : Vocabulary B) : Prop :=
  ∀ s, match K.role s with
  | .arbitrary => True
  | .strictOrder => IsStrictTotalOrder D (M.binary s)
  | .linearOrder => IsLinearOrder D (M.binary s)
  | .totalPreorder => IsPreorder D (M.binary s) ∧ Std.Total (M.binary s)
  | .successor => ∃ lt, IsStrictTotalOrder D lt ∧ IsSuccessorOf (M.binary s) lt
  | .successorOf t => IsSuccessorOf (M.binary s) (M.binary t)

/-- The named relation used for a successor is a strict total order in every obeying model. -/
theorem Model.Obeys.strictOrder_of_successorOf {M : Model U B D} {K : Vocabulary B}
    (h : M.Obeys K) {s t : B} (hs : K.role s = .successorOf t) :
    IsStrictTotalOrder D (M.binary t) := by
  simpa only [K.successorOf_strict s t hs] using h t

/-- Equivalent domains preserve every distinguished interpretation. -/
theorem Model.Obeys.transport {D' : Type*} {M : Model U B D} {K : Vocabulary B}
    (h : M.Obeys K) (e : D ≃ D') : (M.transport e).Obeys K := by
  intro s
  have hr := h s
  cases hs : K.role s <;> simp only [hs] at hr ⊢
  case strictOrder =>
    let hOrder : IsStrictTotalOrder D (M.binary s) := hr
    exact InvImage.isStrictTotalOrder (r := M.binary s) e.symm.injective
  case linearOrder =>
    let hOrder : IsLinearOrder D (M.binary s) := hr
    exact InvImage.isLinearOrder (r := M.binary s) e.symm.injective
  case totalPreorder =>
    let hPre : IsPreorder D (M.binary s) := hr.1
    let hTotal : Std.Total (M.binary s) := hr.2
    exact ⟨InvImage.isPreorder (r := M.binary s) e.symm, InvImage.total (r := M.binary s) e.symm⟩
  case successor =>
    obtain ⟨lt, o, hlt⟩ := hr
    let hOrder : IsStrictTotalOrder D lt := o
    exact ⟨InvImage lt e.symm, InvImage.isStrictTotalOrder (r := lt) e.symm.injective,
      hlt.transport e⟩
  case successorOf => exact hr.transport e

/-- Obedience to the vocabulary is invariant under transport in either direction. -/
@[simp] theorem Model.obeys_transport_iff {D' : Type*} (M : Model U B D) (e : D ≃ D')
    (K : Vocabulary B) : (M.transport e).Obeys K ↔ M.Obeys K :=
  ⟨fun h => by simpa using h.transport e.symm, fun h => h.transport e⟩

/-- The signature meets the vocabulary bounds, and the sentence has an obeying model
 whose carrier lies in the maximum of the two signature universes. -/
def Satisfiable (K : Vocabulary B) (p : Sentence U B) : Prop :=
  K.AllowsSignature U ∧ ∃ (D : Type (max u v)) (M : Model U B D), M.Obeys K ∧ p.Realize M

/-- The signature meets the vocabulary bounds, and the sentence has an obeying model
 on `Fin n` for some `n`. Nonemptiness is part of `Model`. -/
def FinitelySatisfiable (K : Vocabulary B) (p : Sentence U B) : Prop :=
  K.AllowsSignature U ∧ ∃ (n : ℕ) (M : Model U B (Fin n)), M.Obeys K ∧ p.Realize M

/-- Canonical finite satisfiability is equivalent to the signature meeting the vocabulary
bounds and, in any domain universe, the existence of a finite model that obeys the vocabulary
and satisfies the sentence. -/
theorem finitelySatisfiable_iff (K : Vocabulary B) (p : Sentence U B) :
    FinitelySatisfiable K p ↔
      K.AllowsSignature U ∧ ∃ (D : Type w) (M : Model U B D),
        Finite D ∧ M.Obeys K ∧ p.Realize M := by
  constructor
  · rintro ⟨hK, n, M, hM, hp⟩
    let e : Fin n ≃ ULift.{w} (Fin n) := Equiv.ulift.symm
    exact ⟨hK, _, M.transport e, inferInstance, hM.transport e, (p.realize_transport M e).mpr hp⟩
  · rintro ⟨hK, D, M, hf, hM, hp⟩
    let hFinite : Finite D := hf
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin D
    exact ⟨hK, n, M.transport e, hM.transport e, (p.realize_transport M e).mpr hp⟩

/-- A finite model gives a model in the universe of `Satisfiable`. -/
theorem FinitelySatisfiable.satisfiable {K : Vocabulary B} {p : Sentence U B}
    (h : FinitelySatisfiable K p) : Satisfiable K p := by
  obtain ⟨hK, n, M, hM, hp⟩ := h
  let e : Fin n ≃ ULift.{max u v} (Fin n) := Equiv.ulift.symm
  exact ⟨hK, _, M.transport e, hM.transport e, (p.realize_transport M e).mpr hp⟩

end Cslib.Logic.TwoVariable
