/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

namespace WantedExt.Economics.EthicalPreferenceWanted

open MeasureTheory
open scoped ENNReal

abbrev Stream (α : Type*) := ℕ → α

def streamGe {α : Type*} [LE α] (y x : Stream α) : Prop :=
  ∀ n, x n ≤ y n

def streamGt {α : Type*} [LE α] (y x : Stream α) : Prop :=
  streamGe y x ∧ y ≠ x

def streamGg {α : Type*} [LT α] (y x : Stream α) : Prop :=
  ∀ n, x n < y n

def IsFinitePerm (σ : Equiv.Perm ℕ) : Prop :=
  {n | σ n ≠ n}.Finite

theorem isFinitePerm_mul {σ τ : Equiv.Perm ℕ}
    (hσ : IsFinitePerm σ) (hτ : IsFinitePerm τ) :
    IsFinitePerm (σ * τ) :=
  Set.Finite.subset (Set.Finite.union hσ hτ)
    (Equiv.Perm.set_support_mul_subset σ τ)

theorem isFinitePerm_one : IsFinitePerm (1 : Equiv.Perm ℕ) := by
  unfold IsFinitePerm
  have h : {n : ℕ | (1 : Equiv.Perm ℕ) n ≠ n} = ∅ := by
    ext n
    simp
  rw [h]
  exact Set.finite_empty

theorem isFinitePerm_inv {σ : Equiv.Perm ℕ} (hσ : IsFinitePerm σ) :
    IsFinitePerm σ⁻¹ := by
  apply Set.Finite.subset hσ
  intro n hn hσn
  apply hn
  have h2 := Equiv.symm_apply_apply σ n
  rw [hσn] at h2
  exact h2

def finPermSubgroup : Subgroup (Equiv.Perm ℕ) where
  carrier := {σ | IsFinitePerm σ}
  mul_mem' := fun hσ hτ => isFinitePerm_mul hσ hτ
  one_mem' := isFinitePerm_one
  inv_mem' := fun hσ => isFinitePerm_inv hσ

abbrev FinPerm := ↥finPermSubgroup

theorem finPerm_finite_support (s : FinPerm) : {n | s.val n ≠ n}.Finite :=
  s.2

noncomputable def finPermGraph (s : FinPerm) : Finset (ℕ × ℕ) :=
  (finPerm_finite_support s).toFinset.image fun n => (n, s.val n)

theorem finPermGraph_injective : Function.Injective finPermGraph := by
  intro s t h
  ext n
  by_cases hsn : s.val n = n
  · have htn : t.val n = n := by
      by_contra hne
      have hmem : (n, t.val n) ∈ finPermGraph t :=
        Finset.mem_image.mpr
          ⟨n, (finPerm_finite_support t).mem_toFinset.mpr hne, rfl⟩
      rw [← h] at hmem
      obtain ⟨m, hm, hmeq⟩ := Finset.mem_image.mp hmem
      have hmn : m = n := congrArg Prod.fst hmeq
      subst hmn
      exact (finPerm_finite_support s).mem_toFinset.mp hm hsn
    rw [hsn, htn]
  · have hmem : (n, s.val n) ∈ finPermGraph s :=
      Finset.mem_image.mpr
        ⟨n, (finPerm_finite_support s).mem_toFinset.mpr hsn, rfl⟩
    rw [h] at hmem
    obtain ⟨m, hm, hmeq⟩ := Finset.mem_image.mp hmem
    have hmn : m = n := congrArg Prod.fst hmeq
    subst hmn
    exact (congrArg Prod.snd hmeq).symm

theorem countable_finPerm : Countable FinPerm :=
  Function.Injective.countable finPermGraph_injective

def permAct {α : Type*} (s : FinPerm) (x : Stream α) : Stream α :=
  fun n => x (s.val n)

structure Preference (α : Type*) where
  R : α → α → Prop
  complete : ∀ x y, R x y ∨ R y x
  trans : ∀ {x y z}, R x y → R y z → R x z

def StrictPref {α : Type*} (Q : Preference α) (x y : α) : Prop :=
  Q.R x y ∧ ¬Q.R y x

def Indiff {α : Type*} (Q : Preference α) (x y : α) : Prop :=
  Q.R x y ∧ Q.R y x

def DisplaysEquity {α : Type*} (Q : Preference (Stream α)) : Prop :=
  ∀ x y : Stream α, ∀ σ τ : FinPerm,
    StrictPref Q y x ↔ StrictPref Q (permAct τ y) (permAct σ x)

def RespectsWeakPareto {α : Type*} [LT α] (Q : Preference (Stream α)) : Prop :=
  ∀ x y : Stream α, streamGg y x → StrictPref Q y x

def RespectsStrongPareto {α : Type*} [LE α] (Q : Preference (Stream α)) : Prop :=
  ∀ x y : Stream α, streamGt y x → StrictPref Q y x

abbrev UtilVal := ↥(Set.Icc (0 : ℝ) 1)
abbrev UtilStream := Stream UtilVal
abbrev BinVal := Fin 2
abbrev BinStream := Stream BinVal

theorem fin2_of_lt : ∀ {a b : Fin 2}, a < b → a = 0 ∧ b = 1 := by
  decide

theorem binStream_gg_forces (w z : BinStream) (h : streamGg w z) :
    w = (fun _ => 1) ∧ z = (fun _ => 0) := by
  have h2 : ∀ n, z n = 0 ∧ w n = 1 := fun n => fin2_of_lt (h n)
  exact ⟨funext fun n => (h2 n).2, funext fun n => (h2 n).1⟩

def cylinders {α : Type*} (J : Finset ℕ) (B : ↥J → Set α) : Set (Stream α) :=
  {x | ∀ j : ↥J, x ↑j ∈ B j}

noncomputable def innerMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Set α) : ℝ≥0∞ :=
  sSup {y | ∃ t : Set α, t ⊆ s ∧ MeasurableSet t ∧ μ t = y}

noncomputable def outerMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Set α) : ℝ≥0∞ :=
  sInf {y | ∃ t : Set α, s ⊆ t ∧ MeasurableSet t ∧ μ t = y}

def prefGraph {α : Type*} (Q : Preference α) : Set (α × α) :=
  {p | Q.R p.2 p.1}

structure EthicalPreferenceData where
  lam : Measure UtilVal
  lam_intervals : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
    lam {v : UtilVal | a ≤ v.val ∧ v.val ≤ b} = ENNReal.ofReal (b - a)
  bigLambda : Measure UtilStream
  bigLambda_marginals : ∀ (J : Finset ℕ) (B : ↥J → Set UtilVal),
    (∀ j, MeasurableSet (B j)) →
    bigLambda (cylinders J B) = ∏ j, lam (B j)
  prodMeasure : Measure (UtilStream × UtilStream)
  prodMeasure_eq : prodMeasure = bigLambda.prod bigLambda
  IsEthical : Preference UtilStream → Prop
  ethical_iff : ∀ Q : Preference UtilStream,
    IsEthical Q ↔ (DisplaysEquity Q ∧ RespectsWeakPareto Q)
  IsMeasurable : Preference UtilStream → Prop
  measurable_iff : ∀ Q : Preference UtilStream,
    IsMeasurable Q ↔
      innerMeasure prodMeasure (prefGraph Q) =
        outerMeasure prodMeasure (prefGraph Q)
  binBase : Measure BinVal
  binBase_uniform : ∀ b : BinVal, binBase {b} = 2⁻¹
  binLambda : Measure BinStream
  binLambda_marginals : ∀ (J : Finset ℕ) (B : ↥J → Set BinVal),
    (∀ j, MeasurableSet (B j)) →
    binLambda (cylinders J B) = ∏ j, binBase (B j)
  binProdMeasure : Measure (BinStream × BinStream)
  binProdMeasure_eq : binProdMeasure = binLambda.prod binLambda
  IsEthicalBinary : Preference BinStream → Prop
  ethicalBinary_iff : ∀ Q : Preference BinStream,
    IsEthicalBinary Q ↔ (DisplaysEquity Q ∧ RespectsStrongPareto Q)
  IsMeasurableBinary : Preference BinStream → Prop
  measurableBinary_iff : ∀ Q : Preference BinStream,
    IsMeasurableBinary Q ↔
      innerMeasure binProdMeasure (prefGraph Q) =
        outerMeasure binProdMeasure (prefGraph Q)

/-- **Ethical preference relations on infinite utility streams.** `EthicalPreferenceData`
consists of the measures and predicates with the defining conditions below.
`UtilStream` is the set `X = [0, 1]^ℕ` of infinite utility streams. The pointwise
orderings are `streamGe y x` (`y ≥ x`) iff `∀ n, x n ≤ y n`, `streamGt y x`
(`y > x`) iff `y ≥ x ∧ y ≠ x`, and `streamGg y x` (`y ≫ x`) iff `∀ n, x n < y n`.
`IsFinitePerm σ` holds iff `{n | σ n ≠ n}` is finite. The finite permutations form
the countable group `finPermSubgroup` under composition; its elements `FinPerm`
act on streams by `permAct` (`(T_σ x)_n = x_{σ n}`).
`Preference` is a complete transitive relation `R`: for all `x y`, `R x y ∨ R y x`,
and `R x y → R y z → R x z`. Its asymmetric part `StrictPref` (`x ≻ y`) means
`R x y ∧ ¬R y x`, and its symmetric part `Indiff` (`x ∼ y`) means `R x y ∧ R y x`.
`DisplaysEquity` means `y ≻ x ↔ T_τ y ≻ T_σ x` for all streams `x y` and all
independently chosen finite permutations `σ τ`. `RespectsWeakPareto` means
`y ≫ x → y ≻ x`, and `RespectsStrongPareto` means `y > x → y ≻ x`, for all streams
`x y`; these are properties of respecting the weak and strong Pareto orderings.
`IsEthical` (`ethical_iff`) holds exactly for relations displaying equity and
respecting weak Pareto.
`lam` is Lebesgue measure `λ` on `[0, 1]`, specified by
`λ {v | a ≤ v ≤ b} = ENNReal.ofReal (b - a)` for `0 ≤ a ≤ b ≤ 1`.
For finite `J` and measurable coordinate sets `B j`,
`cylinders J B = {x | ∀ j : J, x j ∈ B j}` and `bigLambda` is the infinite product
measure `Λ = λ^ℕ`, specified by `Λ (cylinders J B) = ∏ j, λ (B j)`.
`prodMeasure` is the product `Λ × Λ`. The inner and outer measures are
`innerMeasure μ s = sup {μ t | t ⊆ s, t measurable}` and
`outerMeasure μ s = inf {μ t | s ⊆ t, t measurable}`. `IsMeasurable`
(`measurable_iff`) holds exactly when the graph `prefGraph Q = {(x, y) | y ≽ x}`
has equal inner and outer measures for `prodMeasure`.
On the binary domain `BinStream = {0, 1}^ℕ`, `binBase` is the uniform probability,
specified by `binBase {b} = 2⁻¹` for each `b : BinVal`; `binLambda` is specified by
the same cylinder formula with `binBase`, and `binProdMeasure = binLambda.prod binLambda`.
There `IsEthicalBinary` (`ethicalBinary_iff`) holds exactly for equity plus respect
for the strong Pareto ordering. `IsMeasurableBinary` (`measurableBinary_iff`)
likewise means equality of the graph's inner and outer measures for `binProdMeasure`.

Generations are indexed by `ℕ = {0, 1, …}`, and binary coordinates are `Fin 2`.
Utility coordinates carry the subtype measurable space inherited from the Borel
space of `ℝ`, and binary coordinates carry the discrete measurable space.
Streams carry the corresponding function measurable spaces, and pairs of streams
carry the corresponding product measurable spaces. All measure values, suprema
and infima above are in `ℝ≥0∞`.

Sources: W. R. Zame, "Can intergenerational equity be operationalized?", Theoretical
Economics 2(2):187–202, 2007, https://econtheory.org, Sections 2, 3 and 5; M. Greinecker
and M. Nielsen, "Correction to 'Can intergenerational equity be operationalized?'",
Theoretical Economics 21:325–328, 2026, https://doi.org/10.3982/TE6625, Section 2. -/
def_wanted ethicalPreferenceData : EthicalPreferenceData

end WantedExt.Economics.EthicalPreferenceWanted
