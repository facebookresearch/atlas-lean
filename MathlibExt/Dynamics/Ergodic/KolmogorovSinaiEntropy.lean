/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Order.LiminfLimsup
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kolmogorov–Sinai entropy

Sinai's definition of the entropy of a measure-preserving transformation of a probability space
`(α, μ)`. A finite partition `ξ = {C₁, …, C_r}` of the phase space has Shannon entropy
`H(ξ) = -∑ μ(Cᵢ) log μ(Cᵢ)`; the entropy of `T` relative to `ξ` is the growth rate
`h(T, ξ) = lim (1/n) H(ξ ∨ T⁻¹ξ ∨ ⋯ ∨ T^{-(n-1)}ξ)`, and the Kolmogorov–Sinai entropy is
`h(T) = sup_ξ h(T, ξ)` over all finite measurable partitions.

The entropies take an instance `IsProbabilityMeasure μ`, as in the sources: `H(ξ)` is the
Shannon entropy of the probability vector `(μ(Cᵢ))ᵢ`. For an arbitrary measure the formula is no
entropy: the zero measure would give every map entropy `0`, and an atom of infinite measure
would contribute `negMulLog (∞.toReal) = 0`. Measurable partitions (`IsMeasurablePartition`) and
isomorphism modulo null sets (`IsIsomorphicMod0`) make sense for every measure and take no such
instance.

Partitions are indexed families `ξ : ι → Set α` over a finite type, and the refinement
`ξ ∨ T⁻¹ξ ∨ ⋯ ∨ T^{-(n-1)}ξ` is indexed by words `w : Fin n → ι`, so no atoms are merged and
empty atoms contribute `negMulLog 0 = 0`. The entropy takes values in `ℝ≥0∞`: `h(T, ξ)` is a
`limsup` (equal to the limit, which exists by subadditivity for measure-preserving `T`) and
`h(T)` may be infinite, with no junk value.

## Main results

* `ksEntropy`: the Kolmogorov–Sinai entropy (Ya. G. Sinai, *Kolmogorov–Sinai entropy*,
  Scholarpedia 4(3):2034, Definition 1).
* `ksEntropy_le_of_factor`: a factor has at most the entropy of the system.
* `ksEntropy_eq_of_isomorphic`: invariance under conjugacy by a measure-preserving measurable
  equivalence.
* `IsIsomorphicMod0`, `ksEntropy_eq_of_isIsomorphicMod0`: Kolmogorov–Sinai entropy is an
  invariant of measure-theoretic isomorphism modulo null sets.
* `ksEntropy_id`: the identity has zero entropy.

## References

* Ya. G. Sinai, *On the notion of entropy of a dynamical system*, Dokl. Akad. Nauk SSSR 124
  (1959), 768–771.
* Ya. G. Sinai, *Kolmogorov–Sinai entropy*, Scholarpedia 4(3):2034 (2009),
  http://www.scholarpedia.org/article/Kolmogorov-Sinai_entropy
* O. Sarig, *Lecture Notes on Ergodic Theory*, §4.3,
  https://www.weizmann.ac.il/math/sarigo/sites/math.sarigo/files/uploads/ergodicnotes.pdf
-/

@[expose] public section

namespace MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy

open MeasureTheory Filter Topology
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Finite measurable partition modulo null sets.** A family `ξ : ι → Set α` of measurable
sets is a measurable partition of `(α, μ)` if its members are pairwise disjoint up to
`μ`-null sets and cover `α` up to a `μ`-null set. -/
structure IsMeasurablePartition (μ : Measure α) {ι : Type*} (ξ : ι → Set α) : Prop where
  /-- Every atom is measurable. -/
  measurableSet : ∀ i, MeasurableSet (ξ i)
  /-- Distinct atoms are almost disjoint. -/
  aedisjoint : Pairwise fun i j => AEDisjoint μ (ξ i) (ξ j)
  /-- The atoms cover almost all of `α`. -/
  measure_compl_iUnion : μ (⋃ i, ξ i)ᶜ = 0

/-- **Entropy of a finite partition.** For a probability measure `μ`, the Shannon entropy
`H_μ(ξ) = -∑ᵢ μ(Cᵢ) log μ(Cᵢ)` of a partition `ξ = (Cᵢ)` indexed by a finite type, with the
convention `0 log 0 = 0` (`Real.negMulLog`) (Sinai, Scholarpedia *Kolmogorov–Sinai entropy*;
O. Sarig, *Lecture Notes on Ergodic Theory*, Definition 4.1). The logarithm is natural, as in
Sinai's article; Sarig uses `log₂`, which divides every entropy by `log 2`. -/
noncomputable def partitionEntropy (μ : Measure α) [IsProbabilityMeasure μ] {ι : Type*}
    [Fintype ι] (ξ : ι → Set α) : ℝ :=
  ∑ i, Real.negMulLog (μ (ξ i)).toReal

/-- **Dynamical refinement of a partition.** The partition
`ξ ∨ T⁻¹ξ ∨ ⋯ ∨ T^{-(n-1)}ξ`, indexed by words `w : Fin n → ι`: the atom of `w` is the set of
points `x` with `T^[k] x ∈ ξ (w k)` for every `k < n`, i.e. the points whose `ξ`-itinerary
begins with `w`. -/
def iterateJoin (T : α → α) {ι : Type*} (ξ : ι → Set α) (n : ℕ) : (Fin n → ι) → Set α :=
  fun w => ⋂ k : Fin n, T^[(k : ℕ)] ⁻¹' ξ (w k)

/-- **Entropy of a transformation relative to a partition.** For a probability measure `μ`,
`h_μ(T, ξ) = limsup_{n → ∞} (1/n) H_μ(ξ ∨ T⁻¹ξ ∨ ⋯ ∨ T^{-(n-1)}ξ)`, in `ℝ≥0∞`. For a
measure-preserving `T` the sequence converges by subadditivity, so this is the limit of Sinai,
Scholarpedia *Kolmogorov–Sinai entropy*, and of O. Sarig, *Lecture Notes on Ergodic Theory*,
Definition 4.3. -/
noncomputable def entropyRel (μ : Measure α) [IsProbabilityMeasure μ] (T : α → α) {ι : Type*}
    [Fintype ι] (ξ : ι → Set α) : ℝ≥0∞ :=
  limsup (fun n : ℕ => ENNReal.ofReal (partitionEntropy μ (iterateJoin T ξ n) / n)) atTop

/-- **Kolmogorov–Sinai entropy.** The entropy of a dynamical system `(α, μ, T)` on a
probability space is `h_μ(T) = sup_ξ h_μ(T, ξ)`, the supremum over all finite measurable
partitions `ξ` (Ya. G. Sinai, *Kolmogorov–Sinai entropy*, Scholarpedia 4(3):2034, Definition 1;
introduced in Sinai, Dokl. Akad. Nauk SSSR 124 (1959)). Partitions are indexed by `Fin r`,
`r ∈ ℕ`; the value lies in `ℝ≥0∞`. -/
noncomputable def ksEntropy (μ : Measure α) [IsProbabilityMeasure μ] (T : α → α) : ℝ≥0∞ :=
  ⨆ (r : ℕ) (ξ : Fin r → Set α) (_ : IsMeasurablePartition μ ξ), entropyRel μ T ξ

/-- **Relative entropy is bounded by the Kolmogorov–Sinai entropy.** For every finite
measurable partition `ξ` indexed by `Fin r`, `h_μ(T, ξ) ≤ h_μ(T)`. -/
theorem entropyRel_le_ksEntropy {μ : Measure α} [IsProbabilityMeasure μ] (T : α → α) {r : ℕ}
    {ξ : Fin r → Set α} (hξ : IsMeasurablePartition μ ξ) : entropyRel μ T ξ ≤ ksEntropy μ T :=
  le_iSup_of_le r <| le_iSup_of_le ξ <| le_iSup_of_le hξ le_rfl

/-- **Entropy of a partition is nonnegative** for a probability measure, since every atom has
measure in `[0, 1]` and `-t log t ≥ 0` there. -/
theorem partitionEntropy_nonneg (μ : Measure α) [IsProbabilityMeasure μ] {ι : Type*}
    [Fintype ι] (ξ : ι → Set α) : 0 ≤ partitionEntropy μ ξ :=
  Finset.sum_nonneg fun i _ =>
    Real.negMulLog_nonneg ENNReal.toReal_nonneg <| by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := ξ i))

/-- **Atoms of the dynamical refinement are measurable.** If `T` is measurable and every atom of
`ξ` is measurable, then every atom of `ξ ∨ T⁻¹ξ ∨ ⋯ ∨ T^{-(n-1)}ξ` is measurable. -/
theorem measurableSet_iterateJoin {T : α → α} (hT : Measurable T) {ι : Type*}
    {ξ : ι → Set α} (hξ : ∀ i, MeasurableSet (ξ i)) (n : ℕ) (w : Fin n → ι) :
    MeasurableSet (iterateJoin T ξ n w) :=
  MeasurableSet.iInter fun k => (hξ (w k)).preimage (hT.iterate k)

omit [MeasurableSpace α] [MeasurableSpace β] in
/-- **Dynamical refinement commutes with pullback along a factor map.** If `π ∘ T = S ∘ π`, the
atom of the word `w` in the refinement of the pulled-back partition `π⁻¹η` under `T` is the
preimage under `π` of the atom of `w` in the refinement of `η` under `S`. -/
theorem iterateJoin_preimage {T : α → α} {S : β → β} {π : α → β}
    (hπ : Function.Semiconj π T S) {ι : Type*} (η : ι → Set β) (n : ℕ) (w : Fin n → ι) :
    iterateJoin T (fun i => π ⁻¹' η i) n w = π ⁻¹' iterateJoin S η n w := by
  simp only [iterateJoin, Set.preimage_iInter, ← Set.preimage_comp]
  refine Set.iInter_congr fun k => ?_
  rw [(hπ.iterate_right k).comp_eq]

/-- **Pullback of a measurable partition.** The preimages `π⁻¹ ηᵢ` of the atoms of a measurable
partition `η` of `(β, ν)` under a measure-preserving map `π : (α, μ) → (β, ν)` form a measurable
partition of `(α, μ)`. -/
theorem IsMeasurablePartition.preimage {μ : Measure α} {ν : Measure β} {π : α → β}
    (hπ : MeasurePreserving π μ ν) {ι : Type*} [Countable ι] {η : ι → Set β}
    (hη : IsMeasurablePartition ν η) : IsMeasurablePartition μ (fun i => π ⁻¹' η i) where
  measurableSet i := (hη.measurableSet i).preimage hπ.measurable
  aedisjoint i j hij := by
    change μ (π ⁻¹' η i ∩ π ⁻¹' η j) = 0
    rw [← Set.preimage_inter,
      hπ.measure_preimage ((hη.measurableSet i).inter (hη.measurableSet j)).nullMeasurableSet]
    exact hη.aedisjoint hij
  measure_compl_iUnion := by
    rw [← Set.preimage_iUnion, ← Set.preimage_compl,
      hπ.measure_preimage (MeasurableSet.iUnion hη.measurableSet).compl.nullMeasurableSet]
    exact hη.measure_compl_iUnion

/-- **Relative entropy of a pulled-back partition.** If `π : (α, μ, T) → (β, ν, S)` is a
measure-preserving map of probability spaces with `π ∘ T = S ∘ π`, then
`h_μ(T, π⁻¹η) = h_ν(S, η)` for every finite measurable partition `η` of `β`: the two refinements
have atoms of equal measure. -/
theorem entropyRel_preimage {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {T : α → α} {S : β → β}
    {π : α → β} (hπ : MeasurePreserving π μ ν) (hS : Measurable S)
    (hconj : Function.Semiconj π T S) {ι : Type*} [Fintype ι] {η : ι → Set β}
    (hη : ∀ i, MeasurableSet (η i)) :
    entropyRel μ T (fun i => π ⁻¹' η i) = entropyRel ν S η := by
  have h : ∀ (n : ℕ) (w : Fin n → ι),
      μ (iterateJoin T (fun i => π ⁻¹' η i) n w) = ν (iterateJoin S η n w) := fun n w => by
    rw [iterateJoin_preimage hconj,
      hπ.measure_preimage (measurableSet_iterateJoin hS hη n w).nullMeasurableSet]
  simp only [entropyRel, partitionEntropy, h]

/-- **Entropy does not increase under factors.** If `π` is a measure-preserving map from
`(α, μ, T)` onto `(β, ν, S)`, both on probability spaces, with `π ∘ T = S ∘ π`, then
`h_ν(S) ≤ h_μ(T)`: every finite partition of the factor pulls back to a partition of the system
with the same relative entropy (cf. O. Sarig, *Lecture Notes on Ergodic Theory*, §4.3). -/
theorem ksEntropy_le_of_factor {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {T : α → α} {S : β → β}
    {π : α → β} (hπ : MeasurePreserving π μ ν) (hS : Measurable S)
    (hconj : Function.Semiconj π T S) : ksEntropy ν S ≤ ksEntropy μ T := by
  refine iSup_le fun r => iSup_le fun η => iSup_le fun hη => ?_
  rw [← entropyRel_preimage hπ hS hconj hη.measurableSet]
  exact entropyRel_le_ksEntropy T (hη.preimage hπ)

/-- **Entropy is invariant under conjugacy by a measure-preserving measurable equivalence.** If
a measure-preserving measurable equivalence `e : α ≃ᵐ β` of probability spaces conjugates `T` to
`S` everywhere (`e ∘ T = S ∘ e`), then `h_μ(T) = h_ν(S)`. This everywhere version needs no
measure preservation of `T` or `S`; measure-theoretic isomorphism modulo null sets, the notion
in Sinai's remark that entropy is a metric invariant, is `ksEntropy_eq_of_isIsomorphicMod0`. -/
theorem ksEntropy_eq_of_isomorphic {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {T : α → α} {S : β → β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    (hT : Measurable T) (hS : Measurable S) (hconj : Function.Semiconj e T S) :
    ksEntropy μ T = ksEntropy ν S := by
  refine le_antisymm ?_ (ksEntropy_le_of_factor he hS hconj)
  have hconj' : Function.Semiconj e.symm S T := fun y => by
    apply e.injective
    rw [hconj (e.symm y), e.apply_symm_apply, e.apply_symm_apply]
  exact ksEntropy_le_of_factor (he.symm e) hT hconj'

/-- **Isomorphism modulo null sets.** Two dynamical systems `(α, μ, T)` and `(β, ν, S)` are
isomorphic modulo null sets if there are measure-preserving maps `π : α → β` and `ρ : β → α`
that are inverse to each other almost everywhere (`ρ ∘ π = id` `μ`-a.e., `π ∘ ρ = id` `ν`-a.e.)
and intertwine the dynamics almost everywhere (`π ∘ T = S ∘ π` `μ`-a.e.,
`ρ ∘ S = T ∘ ρ` `ν`-a.e.). This encodes measure-theoretic isomorphism (O. Sarig, *Lecture Notes
on Ergodic Theory*, Definition 1.3: a measure-preserving bijection between invariant sets of
full measure that intertwines the maps) by maps defined almost everywhere: on nonempty spaces an
isomorphism in Sarig's sense, extended by a constant off its domain, gives such `π` and `ρ`.
Fixed points and other null sets play no role, unlike for an everywhere conjugacy. -/
def IsIsomorphicMod0 (μ : Measure α) (T : α → α) (ν : Measure β) (S : β → β) : Prop :=
  ∃ (π : α → β) (ρ : β → α), MeasurePreserving π μ ν ∧ MeasurePreserving ρ ν μ ∧
    ρ ∘ π =ᵐ[μ] id ∧ π ∘ ρ =ᵐ[ν] id ∧ π ∘ T =ᵐ[μ] S ∘ π ∧ ρ ∘ S =ᵐ[ν] T ∘ ρ

/-- **A conjugacy by a measure-preserving measurable equivalence is an isomorphism modulo null
sets.** -/
theorem isIsomorphicMod0_of_measurableEquiv {μ : Measure α} {ν : Measure β} {T : α → α}
    {S : β → β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) (hconj : Function.Semiconj e T S) :
    IsIsomorphicMod0 μ T ν S := by
  have hconj' : Function.Semiconj e.symm S T := fun y => by
    apply e.injective
    rw [hconj (e.symm y), e.apply_symm_apply, e.apply_symm_apply]
  refine ⟨e, e.symm, he, he.symm e, ?_, ?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun x => e.symm_apply_apply x
  · exact Filter.Eventually.of_forall fun y => e.apply_symm_apply y
  · exact Filter.Eventually.of_forall fun x => hconj x
  · exact Filter.Eventually.of_forall fun y => hconj' y

omit [MeasurableSpace β] in
/-- **Almost-everywhere semiconjugacy passes to iterates.** If `T` is quasi-measure-preserving
and `π ∘ T = S ∘ π` almost everywhere, then `π ∘ T^[k] = S^[k] ∘ π` almost everywhere. -/
theorem iterate_comp_ae_eq {μ : Measure α} {T : α → α} {S : β → β} {π : α → β}
    (hT : QuasiMeasurePreserving T μ μ) (hπ : π ∘ T =ᵐ[μ] S ∘ π) (k : ℕ) :
    π ∘ T^[k] =ᵐ[μ] S^[k] ∘ π := by
  induction k with
  | zero => exact Filter.EventuallyEq.rfl
  | succ k ih =>
    have h1 : (π ∘ T^[k]) ∘ T =ᵐ[μ] (S^[k] ∘ π) ∘ T := hT.ae_eq_comp ih
    filter_upwards [h1, hπ] with x hx1 hx2
    simp only [Function.comp_apply] at hx1 hx2 ⊢
    rw [Function.iterate_succ_apply, hx1, hx2, ← Function.iterate_succ_apply]

omit [MeasurableSpace β] in
/-- **Dynamical refinement commutes with pullback, almost everywhere.** If `T` is
quasi-measure-preserving and `π ∘ T = S ∘ π` almost everywhere, then each atom of the
refinement of `π⁻¹η` under `T` agrees almost everywhere with the preimage under `π` of the
corresponding atom of the refinement of `η` under `S`. -/
theorem iterateJoin_preimage_ae_eq {μ : Measure α} {T : α → α} {S : β → β} {π : α → β}
    (hT : QuasiMeasurePreserving T μ μ) (hπ : π ∘ T =ᵐ[μ] S ∘ π) {ι : Type*}
    (η : ι → Set β) (n : ℕ) (w : Fin n → ι) :
    iterateJoin T (fun i => π ⁻¹' η i) n w =ᵐ[μ] π ⁻¹' iterateJoin S η n w := by
  have h : ∀ᵐ x ∂μ, ∀ k : Fin n, π (T^[(k : ℕ)] x) = S^[(k : ℕ)] (π x) :=
    ae_all_iff.2 fun k => (iterate_comp_ae_eq hT hπ k).mono fun x hx => hx
  filter_upwards [h] with x hx
  simp only [iterateJoin, Set.mem_iInter, Set.mem_preimage, hx]

/-- **Relative entropy of a pulled-back partition under an a.e. factor map.** If
`π : (α, μ) → (β, ν)` is a measure-preserving map of probability spaces, `T` is
quasi-measure-preserving, `S` is measurable and `π ∘ T = S ∘ π` almost everywhere, then
`h_μ(T, π⁻¹η) = h_ν(S, η)` for every finite measurable partition `η` of `β`. -/
theorem entropyRel_preimage_of_ae {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {T : α → α} {S : β → β} {π : α → β} (hπ : MeasurePreserving π μ ν)
    (hT : QuasiMeasurePreserving T μ μ) (hS : Measurable S) (hconj : π ∘ T =ᵐ[μ] S ∘ π)
    {ι : Type*} [Fintype ι] {η : ι → Set β} (hη : ∀ i, MeasurableSet (η i)) :
    entropyRel μ T (fun i => π ⁻¹' η i) = entropyRel ν S η := by
  have h : ∀ (n : ℕ) (w : Fin n → ι),
      μ (iterateJoin T (fun i => π ⁻¹' η i) n w) = ν (iterateJoin S η n w) := fun n w => by
    rw [measure_congr (iterateJoin_preimage_ae_eq hT hconj η n w),
      hπ.measure_preimage (measurableSet_iterateJoin hS hη n w).nullMeasurableSet]
  simp only [entropyRel, partitionEntropy, h]

/-- **Entropy does not increase under factors (almost-everywhere form).** If
`π : (α, μ) → (β, ν)` is a measure-preserving map of probability spaces, `T` is
quasi-measure-preserving, `S` is measurable and `π ∘ T = S ∘ π` almost everywhere, then
`h_ν(S) ≤ h_μ(T)`. -/
theorem ksEntropy_le_of_factor_ae {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {T : α → α} {S : β → β} {π : α → β} (hπ : MeasurePreserving π μ ν)
    (hT : QuasiMeasurePreserving T μ μ) (hS : Measurable S) (hconj : π ∘ T =ᵐ[μ] S ∘ π) :
    ksEntropy ν S ≤ ksEntropy μ T := by
  refine iSup_le fun r => iSup_le fun η => iSup_le fun hη => ?_
  rw [← entropyRel_preimage_of_ae hπ hT hS hconj hη.measurableSet]
  exact entropyRel_le_ksEntropy T (hη.preimage hπ)

/-- **Entropy is an invariant of isomorphism modulo null sets.** If two measure-preserving
systems `(α, μ, T)` and `(β, ν, S)` on probability spaces are isomorphic modulo null sets
(`IsIsomorphicMod0`), then `h_μ(T) = h_ν(S)`: "It is clear from the definition that this
entropy is a metric invariant of dynamical system" (Ya. G. Sinai, *Kolmogorov–Sinai entropy*,
Scholarpedia 4(3):2034, after Definition 1), with isomorphism as in O. Sarig, *Lecture Notes on
Ergodic Theory*, Definition 1.3. -/
theorem ksEntropy_eq_of_isIsomorphicMod0 {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {T : α → α} {S : β → β}
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (h : IsIsomorphicMod0 μ T ν S) : ksEntropy μ T = ksEntropy ν S := by
  obtain ⟨π, ρ, hπ, hρ, -, -, hπT, hρS⟩ := h
  exact le_antisymm (ksEntropy_le_of_factor_ae hρ hS.quasiMeasurePreserving hT.measurable hρS)
    (ksEntropy_le_of_factor_ae hπ hT.quasiMeasurePreserving hS.measurable hπT)

/-- **Refinements under the identity.** For the identity map of a probability space and
`n ≥ 1`, the dynamical refinement `ξ ∨ ξ ∨ ⋯ ∨ ξ` of a measurable partition has the same
entropy as `ξ`: the atom of a constant word `(i, …, i)` is `ξ i`, and the atom of a non-constant
word is contained in the intersection of two distinct atoms, a null set. -/
theorem partitionEntropy_iterateJoin_id {μ : Measure α} [IsProbabilityMeasure μ] {r : ℕ}
    {ξ : Fin r → Set α} (hξ : IsMeasurablePartition μ ξ) {n : ℕ} (hn : n ≠ 0) :
    partitionEntropy μ (iterateJoin id ξ n) = partitionEntropy μ ξ := by
  classical
  have hconst : Function.Injective (fun (i : Fin r) (_ : Fin n) => i) := fun i j h => by
    simpa using congrFun h ⟨0, Nat.pos_of_ne_zero hn⟩
  have hzero : ∀ w : Fin n → Fin r, w ∉ Finset.univ.image (fun (i : Fin r) (_ : Fin n) => i) →
      Real.negMulLog (μ (iterateJoin id ξ n w)).toReal = 0 := by
    intro w hw
    have hnc : ∃ k₁ k₂, w k₁ ≠ w k₂ := by
      by_contra h
      push Not at h
      exact hw (Finset.mem_image.2 ⟨w ⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _,
        funext fun k => h _ _⟩)
    obtain ⟨k₁, k₂, hk⟩ := hnc
    have hsub : iterateJoin id ξ n w ⊆ ξ (w k₁) ∩ ξ (w k₂) := fun x hx => by
      simp only [iterateJoin, Function.iterate_id, Set.preimage_id, Set.mem_iInter] at hx
      exact ⟨hx k₁, hx k₂⟩
    have h0 : μ (iterateJoin id ξ n w) = 0 := measure_mono_null hsub (hξ.aedisjoint hk)
    simp [h0]
  unfold partitionEntropy
  rw [← Finset.sum_subset (Finset.subset_univ _) fun w _ hw => hzero w hw,
    Finset.sum_image fun i _ j _ h => hconst h]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : iterateJoin id ξ n (fun _ => i) = ξ i := by
    have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    simp only [iterateJoin, Function.iterate_id, Set.preimage_id]
    exact Set.iInter_const _
  rw [this]

/-- **The identity has zero entropy.** For every probability measure `μ`, `h_μ(id) = 0`: the
dynamical refinements of a finite partition under the identity have bounded entropy, so their
entropy per step tends to `0`. -/
theorem ksEntropy_id (μ : Measure α) [IsProbabilityMeasure μ] : ksEntropy μ id = 0 := by
  refine le_antisymm (iSup_le fun r => iSup_le fun ξ => iSup_le fun hξ => ?_) bot_le
  refine le_of_eq ?_
  unfold entropyRel
  refine Tendsto.limsup_eq ?_
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (partitionEntropy μ ξ / n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat _)
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [partitionEntropy_iterateJoin_id hξ hn]

end MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy

namespace MathlibExt.Dynamics.KolmogorovSinaiWanted

open MeasureTheory Filter Topology Finset
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
open scoped ENNReal

/-! ### Finite-partition comparisons

The partition inequalities and signature approximation shared by the circle rotation and
Bernoulli entropy proofs depend only on probability measures and pullbacks. The namespace
retains the declarations' established public names.
-/

/-- The word-indexed intersections of pullbacks of a literally pairwise disjoint family are
literally pairwise disjoint. This is a set-theoretic fact, with no measure or preservation
hypothesis on `T`. -/
public theorem iterateJoin_pairwise_disjoint {X ι : Type*} {T : X → X} {ξ : ι → Set X}
    (hξ : Pairwise fun a b => Disjoint (ξ a) (ξ b)) (n : ℕ) :
    Pairwise fun a b => Disjoint (iterateJoin T ξ n a) (iterateJoin T ξ n b) := by
  intro a b hab
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hab
  refine Set.disjoint_left.2 fun x hx hy => ?_
  change x ∈ ⋂ j : Fin n, T^[j.val] ⁻¹' ξ (a j) at hx
  change x ∈ ⋂ j : Fin n, T^[j.val] ⁻¹' ξ (b j) at hy
  exact Set.disjoint_left.1 (hξ hk) (Set.mem_iInter.1 hx k) (Set.mem_iInter.1 hy k)

private lemma mul_negMulLog_div {q c : ℝ} (hc : 0 ≤ c) (hqc : c = 0 → q = 0) :
    c * Real.negMulLog (q / c) = Real.negMulLog q + q * Real.log c := by
  rcases eq_or_lt_of_le hc with h | h
  · subst h
    simp [hqc rfl]
  · rcases eq_or_ne q 0 with hq | hq
    · simp [hq]
    · have hcq : c * (q / c) = q := by field_simp
      simp only [Real.negMulLog, Real.log_div hq h.ne']
      calc c * (-(q / c) * (Real.log q - Real.log c))
          = -(c * (q / c)) * (Real.log q - Real.log c) := by ring
        _ = -q * Real.log q + q * Real.log c := by rw [hcq]; ring

private lemma sum_negMulLog_add_le {ι κ : Type*} [Fintype ι] [Fintype κ] (q : ι → κ → ℝ)
    (hq : ∀ i k, 0 ≤ q i k) :
    ∑ i, ∑ k, Real.negMulLog (q i k) + Real.negMulLog (∑ i, ∑ k, q i k) ≤
      ∑ i, Real.negMulLog (∑ k, q i k) + ∑ k, Real.negMulLog (∑ i, q i k) := by
  set c : κ → ℝ := fun k => ∑ i, q i k with hc_def
  set s := ∑ i, ∑ k, q i k with hs_def
  have hc0 : ∀ k, 0 ≤ c k := fun k => sum_nonneg fun i _ => hq i k
  have hs : s = ∑ k, c k := Finset.sum_comm
  have hqc : ∀ i k, c k = 0 → q i k = 0 := fun i k h =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hq j k)).1 h i (mem_univ _)
  rcases eq_or_lt_of_le (sum_nonneg fun k _ => hc0 k : 0 ≤ ∑ k, c k) with h0 | hpos
  · have hc : ∀ k, c k = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hc0 k)).1 h0.symm k (mem_univ _)
    have h : ∀ i k, q i k = 0 := fun i k => hqc i k (hc k)
    simp [s, h]
  rw [← hs] at hpos
  have key : ∀ i, ∑ k, (Real.negMulLog (q i k) + q i k * Real.log (c k)) ≤
      Real.negMulLog (∑ k, q i k) + (∑ k, q i k) * Real.log s := by
    intro i
    have hJ := Real.concaveOn_negMulLog.le_map_sum (t := univ) (w := fun k => c k / s)
      (p := fun k => q i k / c k) (fun k _ => div_nonneg (hc0 k) hpos.le)
      (by rw [← sum_div, ← hs, div_self hpos.ne'])
      (fun k _ => Set.mem_Ici.2 (div_nonneg (hq i k) (hc0 k)))
    have hsum : ∑ k, (c k / s) • (q i k / c k) = (∑ k, q i k) / s := by
      rw [sum_div]
      refine sum_congr rfl fun k _ => ?_
      rcases eq_or_ne (c k) 0 with h | h
      · simp [h, hqc i k h]
      · rw [smul_eq_mul]
        field_simp
    rw [hsum] at hJ
    have h1 : ∑ k, (Real.negMulLog (q i k) + q i k * Real.log (c k)) =
        s * ∑ k, (c k / s) • Real.negMulLog (q i k / c k) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [smul_eq_mul, ← mul_negMulLog_div (hc0 k) (hqc i k)]
      field_simp
    have h2 : Real.negMulLog (∑ k, q i k) + (∑ k, q i k) * Real.log s =
        s * Real.negMulLog ((∑ k, q i k) / s) :=
      (mul_negMulLog_div hpos.le fun h => absurd h hpos.ne').symm
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hJ hpos.le
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => key i
  simp only [sum_add_distrib] at hsum
  rw [← sum_mul] at hsum
  have h3 : ∑ i, ∑ k, q i k * Real.log (c k) = - ∑ k, Real.negMulLog (c k) := by
    rw [sum_comm]
    simp only [Real.negMulLog, ← sum_mul, c]
    simp
  have h4 : s * Real.log s = - Real.negMulLog s := by simp [Real.negMulLog]
  rw [h3, ← hs_def, h4] at hsum
  linarith

private lemma sum_negMulLog_le_log_card {κ : Type*} (S : Finset κ) (x : κ → ℝ)
    (hx : ∀ k ∈ S, 0 ≤ x k) :
    ∑ k ∈ S, Real.negMulLog (x k) ≤
      Real.negMulLog (∑ k ∈ S, x k) + (∑ k ∈ S, x k) * Real.log S.card := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have hN : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hJ := Real.concaveOn_negMulLog.le_map_sum (t := S) (w := fun _ => (S.card : ℝ)⁻¹)
    (p := x) (fun _ _ => inv_nonneg.2 hN.le) (by simp [hN.ne'])
    (fun k hk => Set.mem_Ici.2 (hx k hk))
  simp only [smul_eq_mul, ← mul_sum] at hJ
  have h := mul_le_mul_of_nonneg_left hJ hN.le
  rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul, inv_mul_eq_div,
    mul_negMulLog_div hN.le fun h => absurd h hN.ne'] at h
  exact h

private lemma negMulLog_sum_le {κ : Type*} (S : Finset κ) (x : κ → ℝ)
    (hx : ∀ k ∈ S, 0 ≤ x k) :
    Real.negMulLog (∑ k ∈ S, x k) ≤ ∑ k ∈ S, Real.negMulLog (x k) := by
  rw [Real.negMulLog, neg_mul, sum_mul, ← sum_neg_distrib]
  refine sum_le_sum fun k hk => ?_
  rcases eq_or_lt_of_le (hx k hk) with h | h
  · simp [← h]
  · rw [Real.negMulLog, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log h (single_le_sum hx hk)) h.le

section Partitions

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma sum_measure_inter [IsFiniteMeasure μ] {ι : Type*} [Fintype ι] {ξ : ι → Set Ω}
    (hξ : IsMeasurablePartition μ ξ) {B : Set Ω} (hB : MeasurableSet B) :
    ∑ i, (μ (ξ i ∩ B)).toReal = (μ B).toReal := by
  have h1 : μ (B ∩ ⋃ i, ξ i) = μ B := measure_inter_conull hξ.measure_compl_iUnion
  have h2 : μ (⋃ i, ξ i ∩ B) = ∑ i, μ (ξ i ∩ B) := by
    rw [measure_iUnion₀ ?_ ?_, tsum_fintype]
    · exact fun i j hij =>
        (hξ.aedisjoint hij).mono Set.inter_subset_left Set.inter_subset_left
    · exact fun i => ((hξ.measurableSet i).inter hB).nullMeasurableSet
  rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top μ _), ← h2, ← h1, Set.inter_iUnion]
  simp_rw [Set.inter_comm B]

private lemma isMeasurablePartition_join {ι κ : Type*} {ξ : ι → Set Ω} {η : κ → Set Ω}
    (hξ : IsMeasurablePartition μ ξ) (hη : IsMeasurablePartition μ η) :
    IsMeasurablePartition μ (fun p : ι × κ => ξ p.1 ∩ η p.2) where
  measurableSet p := (hξ.measurableSet p.1).inter (hη.measurableSet p.2)
  aedisjoint p q hpq := by
    by_cases h : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h h2)
      exact (hη.aedisjoint h2).mono Set.inter_subset_right Set.inter_subset_right
    · exact (hξ.aedisjoint h).mono Set.inter_subset_left Set.inter_subset_left
  measure_compl_iUnion := by
    refine measure_mono_null (t := (⋃ i, ξ i)ᶜ ∪ (⋃ j, η j)ᶜ) ?_
      (measure_union_null hξ.measure_compl_iUnion hη.measure_compl_iUnion)
    intro x hx
    by_contra h
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_iUnion] at h
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
    exact hx (Set.mem_iUnion.2 ⟨(i, j), hi, hj⟩)

/-- If `T` preserves `μ` and `ξ` is a countable measurable partition modulo `μ`-null sets,
the word-indexed join of the pullbacks by `T^[k]` for `k < n` is also a measurable partition
modulo `μ`-null sets. Neither invertibility nor a probability-measure assumption is needed. -/
public theorem isMeasurablePartition_iterateJoin {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {ι : Type*} [Countable ι] {ξ : ι → Set Ω} (hξ : IsMeasurablePartition μ ξ) (n : ℕ) :
    IsMeasurablePartition μ (iterateJoin T ξ n) where
  measurableSet w := measurableSet_iterateJoin hT.measurable hξ.measurableSet n w
  aedisjoint w w' hww' := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hww'
    change μ (_ ∩ _) = 0
    refine measure_mono_null (t := T^[k] ⁻¹' (ξ (w k) ∩ ξ (w' k))) ?_ ?_
    · intro x hx
      simp only [iterateJoin, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage] at hx ⊢
      exact ⟨hx.1 k, hx.2 k⟩
    · rw [(hT.iterate k).measure_preimage
        ((hξ.measurableSet _).inter (hξ.measurableSet _)).nullMeasurableSet]
      exact hξ.aedisjoint hk
  measure_compl_iUnion := by
    refine measure_mono_null (t := ⋃ k : Fin n, T^[k] ⁻¹' (⋃ i, ξ i)ᶜ) ?_
      (measure_iUnion_null fun k => ?_)
    · intro x hx
      by_contra h
      have h' : ∀ k : Fin n, ∃ i, T^[k] x ∈ ξ i := fun k => by
        by_contra hk
        push Not at hk
        exact h (Set.mem_iUnion.2 ⟨k, by simpa using hk⟩)
      choose w hw using h'
      exact hx (Set.mem_iUnion.2 ⟨w, Set.mem_iInter.2 hw⟩)
    · rw [(hT.iterate k).measure_preimage
        (MeasurableSet.iUnion hξ.measurableSet).compl.nullMeasurableSet]
      exact hξ.measure_compl_iUnion

variable [IsProbabilityMeasure μ]

private lemma partitionEntropy_congr {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ξ : ι → Set Ω} {η : κ → Set Ω} (e : ι ≃ κ) (h : ∀ i, μ (ξ i) = μ (η (e i))) :
    partitionEntropy μ ξ = partitionEntropy μ η := by
  unfold partitionEntropy
  exact Fintype.sum_equiv e _ _ fun i => by rw [h]

private lemma partitionEntropy_preimage {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {ι : Type*} [Fintype ι] {ξ : ι → Set Ω} (hξ : ∀ i, MeasurableSet (ξ i)) :
    partitionEntropy μ (fun i => T ⁻¹' ξ i) = partitionEntropy μ ξ := by
  unfold partitionEntropy
  simp only [hT.measure_preimage (hξ _).nullMeasurableSet]

private lemma partitionEntropy_submod {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    {A : ι → Set Ω} {B : κ → Set Ω} {C : ν → Set Ω} (hA : IsMeasurablePartition μ A)
    (hB : ∀ j, MeasurableSet (B j)) (hC : IsMeasurablePartition μ C) :
    partitionEntropy μ (fun p : ι × κ × ν => A p.1 ∩ B p.2.1 ∩ C p.2.2) +
        partitionEntropy μ B ≤
      partitionEntropy μ (fun p : ι × κ => A p.1 ∩ B p.2) +
        partitionEntropy μ (fun p : κ × ν => B p.1 ∩ C p.2) := by
  set p : κ → ι → ν → ℝ := fun j i k => (μ (A i ∩ B j ∩ C k)).toReal with hp
  have hk : ∀ j i, ∑ k, p j i k = (μ (A i ∩ B j)).toReal := fun j i => by
    rw [← sum_measure_inter hC ((hA.measurableSet i).inter (hB j))]
    simp only [p, Set.inter_comm (C _)]
  have hi : ∀ j k, ∑ i, p j i k = (μ (B j ∩ C k)).toReal := fun j k => by
    rw [← sum_measure_inter hA ((hB j).inter (hC.measurableSet k))]
    simp only [p, Set.inter_assoc]
  have hik : ∀ j, ∑ i, (μ (A i ∩ B j)).toReal = (μ (B j)).toReal := fun j =>
    sum_measure_inter hA (hB j)
  have hsum := sum_le_sum fun j (_ : j ∈ univ) =>
    sum_negMulLog_add_le (p j) (fun _ _ => ENNReal.toReal_nonneg)
  simp only [hk, hi, hik, sum_add_distrib, p] at hsum
  unfold partitionEntropy
  simp only [Fintype.sum_prod_type]
  have e1 : ∑ i, ∑ j, ∑ k, Real.negMulLog (μ (A i ∩ B j ∩ C k)).toReal =
      ∑ j, ∑ i, ∑ k, Real.negMulLog (μ (A i ∩ B j ∩ C k)).toReal := Finset.sum_comm
  have e2 : ∑ i, ∑ j, Real.negMulLog (μ (A i ∩ B j)).toReal =
      ∑ j, ∑ i, Real.negMulLog (μ (A i ∩ B j)).toReal := Finset.sum_comm
  rw [e1, e2]
  linarith

private lemma partitionEntropy_le_join {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ξ : ι → Set Ω} {η : κ → Set Ω} (hξ : ∀ i, MeasurableSet (ξ i))
    (hη : IsMeasurablePartition μ η) :
    partitionEntropy μ ξ ≤ partitionEntropy μ (fun p : ι × κ => ξ p.1 ∩ η p.2) := by
  unfold partitionEntropy
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_measure_inter hη (hξ i)]
  simp only [Set.inter_comm (η _)]
  exact negMulLog_sum_le _ _ fun _ _ => ENNReal.toReal_nonneg

/-- Let `μ` be a probability measure on `Ω`. Let `ξ : ι → Set Ω` be a finitely indexed family
of measurable sets that are literally pairwise disjoint, not just disjoint modulo null sets.
Let `η : κ → Set Ω` be a finite measurable partition modulo `μ`-null sets. If every atom `η j`
is contained in its selected set `ξ (select j)`, then `H(ξ) ≤ H(η)`. Entropies use natural
logarithms, with zero-mass sets contributing zero. -/
public theorem partitionEntropy_le_of_disjoint_refinement {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ξ : ι → Set Ω} {η : κ → Set Ω} (hξ : ∀ i, MeasurableSet (ξ i))
    (hdisj : Pairwise fun i j => Disjoint (ξ i) (ξ j)) (hη : IsMeasurablePartition μ η)
    (select : κ → ι) (hsub : ∀ j, η j ⊆ ξ (select j)) :
    partitionEntropy μ ξ ≤ partitionEntropy μ η := by
  classical
  refine (partitionEntropy_le_join hξ hη).trans (le_of_eq ?_)
  unfold partitionEntropy
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (select j)]
  · rw [Set.inter_eq_right.mpr (hsub j)]
  · intro i _ hi
    have h := Set.disjoint_iff_inter_eq_empty.1 ((hdisj hi).mono_right (hsub j))
    simp [h, Real.negMulLog]
  · simp

end Partitions

section Chain

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [MeasurableSpace Ω] in
private lemma iterateJoin_cons (T : Ω → Ω) {ι : Type*} (ζ : ι → Set Ω) (n : ℕ) (a : ι)
    (w : Fin n → ι) :
    iterateJoin T ζ (n + 1) (Fin.cons a w) = ζ a ∩ T ⁻¹' iterateJoin T ζ n w := by
  ext x
  simp [iterateJoin, Fin.forall_fin_succ, Function.iterate_succ_apply]

omit [MeasurableSpace Ω] in
private lemma iterateJoin_join (T : Ω → Ω) {ι κ : Type*} (ξ : ι → Set Ω) (η : κ → Set Ω)
    (n : ℕ) (w : Fin n → ι × κ) :
    iterateJoin T (fun p : ι × κ => ξ p.1 ∩ η p.2) n w =
      iterateJoin T ξ n (fun k => (w k).1) ∩ iterateJoin T η n (fun k => (w k).2) := by
  ext x
  simp [iterateJoin, forall_and]

variable [IsProbabilityMeasure μ]

private lemma partitionEntropy_iterateJoin_succ (T : Ω → Ω) {ι : Type*} [Fintype ι]
    (ζ : ι → Set Ω) (n : ℕ) :
    partitionEntropy μ (fun p : ι × (Fin n → ι) => ζ p.1 ∩ T ⁻¹' iterateJoin T ζ n p.2) =
      partitionEntropy μ (iterateJoin T ζ (n + 1)) :=
  partitionEntropy_congr (Fin.consEquiv fun _ => ι) fun p => by
    rw [Fin.consEquiv_apply, iterateJoin_cons]

/-- On a probability space with measure `μ`, let `T` preserve `μ` and let `ξ` and `η` be finite
measurable partitions modulo `μ`-null sets. Write `ξⁿ` and `ηⁿ` for the joins of their pullbacks
by `T^[k]`, `0 ≤ k < n`. Then `H(ξⁿ) ≤ H(ηⁿ) + n (H(ξ ∨ η) - H(η))`, where the join pairs
atoms by intersection. Entropies use natural logarithms and zero-mass atoms contribute zero. -/
public theorem partitionEntropy_iterateJoin_le {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {ξ : ι → Set Ω} {η : κ → Set Ω}
    (hξ : IsMeasurablePartition μ ξ) (hη : IsMeasurablePartition μ η) (n : ℕ) :
    partitionEntropy μ (iterateJoin T ξ n) ≤ partitionEntropy μ (iterateJoin T η n) +
      n * (partitionEntropy μ (fun p : ι × κ => ξ p.1 ∩ η p.2) - partitionEntropy μ η) := by
  set ζ := fun p : ι × κ => ξ p.1 ∩ η p.2 with hζ_def
  have hζ : IsMeasurablePartition μ ζ := isMeasurablePartition_join hξ hη
  have hX := isMeasurablePartition_iterateJoin hT hξ
  have hE := isMeasurablePartition_iterateJoin hT hη
  have hZ := isMeasurablePartition_iterateJoin hT hζ
  have hZn : ∀ n, partitionEntropy μ (iterateJoin T ζ n) ≤
      partitionEntropy μ (iterateJoin T η n) +
        n * (partitionEntropy μ ζ - partitionEntropy μ η) := by
    intro n
    induction n with
    | zero =>
      simp [partitionEntropy, iterateJoin]
    | succ n ih =>
      have F1 : partitionEntropy μ
          (fun q : ι × κ × (Fin n → ι × κ) =>
            ξ q.1 ∩ η q.2.1 ∩ T ⁻¹' iterateJoin T ζ n q.2.2) =
          partitionEntropy μ (iterateJoin T ζ (n + 1)) := by
        rw [← partitionEntropy_iterateJoin_succ]
        exact partitionEntropy_congr (Equiv.prodAssoc _ _ _).symm fun _ => rfl
      have S1 := partitionEntropy_submod (μ := μ) hξ hη.measurableSet
        ((hZ n).preimage hT)
      have S2 := partitionEntropy_submod (μ := μ) hη
        (fun v => ((hE n).measurableSet v).preimage hT.measurable) ((hX n).preimage hT)
      have Fa : partitionEntropy μ
          (fun p : κ × (Fin n → ι × κ) => η p.1 ∩ T ⁻¹' iterateJoin T ζ n p.2) =
          partitionEntropy μ (fun p : κ × (Fin n → κ) × (Fin n → ι) =>
            η p.1 ∩ T ⁻¹' iterateJoin T η n p.2.1 ∩ T ⁻¹' iterateJoin T ξ n p.2.2) := by
        refine partitionEntropy_congr ((Equiv.refl κ).prodCongr
          ((Equiv.arrowProdEquivProdArrow _ _ _).trans (Equiv.prodComm _ _))) fun ⟨j, w⟩ => ?_
        change μ (η j ∩ T ⁻¹' iterateJoin T ζ n w) = μ (η j ∩
          T ⁻¹' iterateJoin T η n (fun k => (w k).2) ∩ T ⁻¹' iterateJoin T ξ n (fun k => (w k).1))
        rw [hζ_def, iterateJoin_join, Set.preimage_inter, Set.inter_assoc,
          Set.inter_comm (T ⁻¹' iterateJoin T ξ n _)]
      have Fb := partitionEntropy_preimage hT (hE n).measurableSet
      have Fc := partitionEntropy_iterateJoin_succ (μ := μ) T η n
      have Fd : partitionEntropy μ (fun p : (Fin n → κ) × (Fin n → ι) =>
            T ⁻¹' iterateJoin T η n p.1 ∩ T ⁻¹' iterateJoin T ξ n p.2) =
          partitionEntropy μ (iterateJoin T ζ n) := by
        refine partitionEntropy_congr
          ((Equiv.prodComm _ _).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm) fun p => ?_
        rw [← Set.preimage_inter, hT.measure_preimage
          (((hE n).measurableSet _).inter ((hX n).measurableSet _)).nullMeasurableSet,
          iterateJoin_join, Set.inter_comm]
        rfl
      rw [F1] at S1
      rw [Fb, Fc, Fd] at S2
      rw [Fa] at S1
      push_cast
      linarith
  calc partitionEntropy μ (iterateJoin T ξ n)
      ≤ partitionEntropy μ (fun p : (Fin n → ι) × (Fin n → κ) =>
          iterateJoin T ξ n p.1 ∩ iterateJoin T η n p.2) :=
        partitionEntropy_le_join (hX n).measurableSet (hE n)
    _ = partitionEntropy μ (iterateJoin T ζ n) :=
        partitionEntropy_congr (Equiv.arrowProdEquivProdArrow _ _ _).symm fun p => by
          rw [iterateJoin_join]
          rfl
    _ ≤ _ := hZn n

end Chain

section Fano

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma negMulLog_add_mul_log_le {q c : ℝ} (hq : 0 ≤ q) (hqc : q ≤ c) :
    Real.negMulLog q + q * Real.log c ≤ c - q := by
  rcases eq_or_lt_of_le hq with h | h
  · simp only [← h, Real.negMulLog_zero, zero_mul, add_zero, sub_zero]
    linarith
  · have hc : 0 < c := h.trans_le hqc
    have h1 := Real.log_le_sub_one_of_pos (div_pos hc h)
    rw [Real.log_div hc.ne' h.ne'] at h1
    have h2 : q * (Real.log c - Real.log q) ≤ q * (c / q - 1) := mul_le_mul_of_nonneg_left h1 hq
    have h3 : q * (c / q - 1) = c - q := by field_simp
    rw [Real.negMulLog]
    linarith

/-- **A Fano-type bound.** If `g` matches the atoms of `ξ` injectively with atoms of `η` and
`δ = ∑ μ(ξ i \ η (g i))`, then `H(ξ ∨ η) - H(η) ≤ δ - δ log δ + δ log |ι × κ|`. -/
private lemma partitionEntropy_join_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ξ : ι → Set Ω} {η : κ → Set Ω} (hξ : IsMeasurablePartition μ ξ)
    (hη : IsMeasurablePartition μ η) {g : ι → κ} (hg : Function.Injective g) :
    partitionEntropy μ (fun p : ι × κ => ξ p.1 ∩ η p.2) - partitionEntropy μ η ≤
      (∑ i, (μ (ξ i \ η (g i))).toReal) + Real.negMulLog (∑ i, (μ (ξ i \ η (g i))).toReal) +
        (∑ i, (μ (ξ i \ η (g i))).toReal) * Real.log (Fintype.card (ι × κ)) := by
  classical
  set q : ι × κ → ℝ := fun p => (μ (ξ p.1 ∩ η p.2)).toReal with hq_def
  set c : κ → ℝ := fun j => (μ (η j)).toReal with hc_def
  set δ := ∑ i, (μ (ξ i \ η (g i))).toReal with hδ_def
  have hq0 : ∀ p, 0 ≤ q p := fun p => ENNReal.toReal_nonneg
  have hcol : ∀ j, ∑ i, q (i, j) = c j := fun j => sum_measure_inter hξ (hη.measurableSet j)
  have hrow : ∀ i, ∑ j, q (i, j) = (μ (ξ i)).toReal := fun i => by
    rw [← sum_measure_inter hη (hξ.measurableSet i)]
    simp only [q, Set.inter_comm (η _)]
  have hdiag : ∀ i, (μ (ξ i)).toReal = q (i, g i) + (μ (ξ i \ η (g i))).toReal := fun i => by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_inter_add_sdiff _ (hη.measurableSet (g i))]
  have htot : ∑ i, (μ (ξ i)).toReal = 1 := by
    have := sum_measure_inter hξ (μ := μ) MeasurableSet.univ
    simpa using this
  have hctot : ∑ j, c j = 1 := by
    have := sum_measure_inter hη (μ := μ) MeasurableSet.univ
    simpa using this
  have hqc : ∀ p, q p ≤ c p.2 := fun p =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_right)
  have hc1 : ∀ j, c j ≤ 1 := fun j => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := η j))
  set ψ : ι × κ → ℝ := fun p => Real.negMulLog (q p) + q p * Real.log (c p.2) with hψ_def
  have hsplit : partitionEntropy μ (fun p : ι × κ => ξ p.1 ∩ η p.2) -
      partitionEntropy μ η = ∑ p, ψ p := by
    have h1 : ∑ p, q p * Real.log (c p.2) = - ∑ j, Real.negMulLog (c j) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [← sum_mul, hcol, Real.negMulLog, neg_mul, sum_neg_distrib, neg_neg]
    simp only [partitionEntropy, ψ, sum_add_distrib, h1]
    ring
  set D := (univ : Finset (ι × κ)).filter fun p => p.2 = g p.1 with hD
  set O := (univ : Finset (ι × κ)).filter fun p => ¬ p.2 = g p.1 with hO
  have hsumD : ∀ f : ι × κ → ℝ, ∑ p ∈ D, f p = ∑ i, f (i, g i) := fun f => by
    rw [hD, sum_filter, Fintype.sum_prod_type]
    simp
  have hqO : ∑ p ∈ O, q p = δ := by
    have h := sum_filter_add_sum_filter_not (univ : Finset (ι × κ)) (fun p => p.2 = g p.1) q
    rw [← hD, ← hO, hsumD, Fintype.sum_prod_type] at h
    simp only [hrow, htot] at h
    have h2 : ∑ i, (μ (ξ i)).toReal = ∑ i, q (i, g i) + δ := by
      rw [hδ_def, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => hdiag i
    linarith
  have hDle : ∑ p ∈ D, ψ p ≤ δ := by
    rw [hsumD]
    have h1 : ∑ i, ψ (i, g i) ≤ ∑ i, (c (g i) - q (i, g i)) :=
      sum_le_sum fun i _ => negMulLog_add_mul_log_le (hq0 _) (hqc _)
    have h2 : ∑ i, c (g i) ≤ ∑ j, c j := by
      rw [← sum_image (f := c) (s := univ) (g := g) fun i _ j _ h => hg h]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => ENNReal.toReal_nonneg
    have h3 : ∑ i, (μ (ξ i)).toReal = ∑ i, q (i, g i) + δ := by
      rw [hδ_def, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => hdiag i
    rw [sum_sub_distrib] at h1
    linarith
  have hOle : ∑ p ∈ O, ψ p ≤ Real.negMulLog δ + δ * Real.log (Fintype.card (ι × κ)) := by
    have h1 : ∑ p ∈ O, ψ p ≤ ∑ p ∈ O, Real.negMulLog (q p) := sum_le_sum fun p _ => by
      have : q p * Real.log (c p.2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hq0 p) (Real.log_nonpos ENNReal.toReal_nonneg (hc1 _))
      simp only [ψ]
      linarith
    have h2 := sum_negMulLog_le_log_card O q fun p _ => hq0 p
    rw [hqO] at h2
    have h3 : δ * Real.log O.card ≤ δ * Real.log (Fintype.card (ι × κ)) := by
      rcases O.eq_empty_or_nonempty with hOe | hOne
      · rw [← hqO, hOe]
        simp
      · refine mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hOne.card_pos)
          (by exact_mod_cast card_le_univ O)) ?_
        rw [← hqO]
        exact sum_nonneg fun p _ => hq0 p
    linarith
  rw [hsplit, ← sum_filter_add_sum_filter_not univ (fun p : ι × κ => p.2 = g p.1), ← hD, ← hO]
  linarith

end Fano

/-- On a probability space with measure `μ`, the entropy of a finite measurable partition `F`
modulo `μ`-null sets is at most `log S.card` if all atoms of nonzero measure have labels in `S`.
This uses natural logarithms; zero-mass atoms contribute zero. -/
public theorem partitionEntropy_le_log_card {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : Type*} [Fintype W] {F : W → Set Ω}
    (hF : IsMeasurablePartition μ F) (S : Finset W) (hS : ∀ w, μ (F w) ≠ 0 → w ∈ S) :
    partitionEntropy μ F ≤ Real.log S.card := by
  have hz : ∀ w ∈ univ, w ∉ S → (μ (F w)).toReal = 0 := fun w _ hw => by
    have : μ (F w) = 0 := by
      by_contra h
      exact hw (hS w h)
    simp [this]
  have h1 : ∑ w ∈ S, (μ (F w)).toReal = 1 := by
    rw [sum_subset (subset_univ S) hz]
    simpa using sum_measure_inter hF (μ := μ) MeasurableSet.univ
  unfold partitionEntropy
  rw [← sum_subset (subset_univ S) fun w _ hw => by rw [hz w (mem_univ _) hw,
    Real.negMulLog_zero]]
  have := sum_negMulLog_le_log_card S (fun w => (μ (F w)).toReal)
    fun _ _ => ENNReal.toReal_nonneg
  rwa [h1, Real.negMulLog_one, one_mul, zero_add] at this

/-- Let `ξ` be a finite measurable partition modulo null sets of a probability space with
measure `μ`. Suppose each atom can be approximated arbitrarily closely in symmetric-difference
measure by a measurable set `B i` in `C`. For any `ε > 0`, one can choose these sets so that
their Boolean membership-signature partition `η` satisfies `H(ξ ∨ η) - H(η) < ε`. The sets
`B i` need not be disjoint; the signature atoms are literally disjoint and cover the space.
Here `H` uses natural logarithms and zero-mass atoms contribute zero. -/
public theorem exists_signaturePartition_of_approx {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ℕ} {ξ : Fin r → Set Ω}
    (hξ : IsMeasurablePartition μ ξ) (C : Set (Set Ω))
    (happrox : ∀ (i : Fin r) (δ : ℝ), 0 < δ → ∃ B, B ∈ C ∧ MeasurableSet B ∧
      μ (symmDiff B (ξ i)) < ENNReal.ofReal δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Fin r → Set Ω, (∀ i, B i ∈ C) ∧
      let η : (Fin r → Bool) → Set Ω := fun s => ⋂ i, if s i then B i else (B i)ᶜ
      IsMeasurablePartition μ η ∧ (Pairwise fun s s' => Disjoint (η s) (η s')) ∧
        partitionEntropy μ (fun p : Fin r × (Fin r → Bool) => ξ p.1 ∩ η p.2) -
          partitionEntropy μ η < ε := by
  classical
  set N : ℝ := (Fintype.card (Fin r × (Fin r → Bool)) : ℝ)
  set f : ℝ → ℝ := fun δ => δ + Real.negMulLog δ + δ * Real.log N with hf_def
  have hf : Continuous f := by
    have := Real.continuous_negMulLog
    fun_prop
  have hf0 : f 0 = 0 := by simp [f]
  obtain ⟨δ₀, hδ₀, hδ₀f⟩ := Metric.continuous_iff.1 hf 0 ε hε
  set ε' := δ₀ / (r * r + 1) with hε'_def
  have hε' : 0 < ε' := by positivity
  have hBexists : ∀ i, ∃ B, B ∈ C ∧ MeasurableSet B ∧
      μ (symmDiff B (ξ i)) < ENNReal.ofReal ε' :=
    fun i => happrox i ε' hε'
  choose B hBC hB hBε using hBexists
  set η : (Fin r → Bool) → Set Ω := fun s => ⋂ i, if s i then B i else (B i)ᶜ with hη_def
  have hηm : ∀ s, MeasurableSet (η s) := fun s => MeasurableSet.iInter fun i => by
    split_ifs
    · exact hB i
    · exact (hB i).compl
  have hdisj : Pairwise fun s s' => Disjoint (η s) (η s') := fun s s' hss' => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hss'
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have h1 := Set.mem_iInter.1 hx i
    have h2 := Set.mem_iInter.1 hx' i
    cases hs : s i <;> cases hs' : s' i <;> simp_all
  have hcover : ∀ x, x ∈ η (fun i => decide (x ∈ B i)) := fun x =>
    Set.mem_iInter.2 fun i => by by_cases h : x ∈ B i <;> simp [h]
  have hη : IsMeasurablePartition μ η :=
    { measurableSet := hηm
      aedisjoint := fun s s' h => (hdisj h).aedisjoint
      measure_compl_iUnion := by
        rw [show (⋃ s, η s)ᶜ = ∅ from Set.compl_empty_iff.2
          (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨_, hcover x⟩)]
        exact measure_empty }
  set g : Fin r → (Fin r → Bool) := fun i j => decide (j = i) with hg_def
  have hg : Function.Injective g := fun i i' h => by
    have := congrFun h i
    simpa [g] using this
  have hsub : ∀ i, ξ i \ η (g i) ⊆
      (⋃ j, symmDiff (B j) (ξ j)) ∪ ⋃ j, ⋃ (_ : j ≠ i), ξ i ∩ ξ j := by
    intro i x ⟨hxi, hxη⟩
    obtain ⟨j, hj⟩ : ∃ j, x ∉ (if g i j then B j else (B j)ᶜ) := by
      by_contra h
      push Not at h
      exact hxη (Set.mem_iInter.2 h)
    by_cases hji : j = i
    · subst hji
      simp only [g, decide_true, ite_true] at hj
      exact Or.inl (Set.mem_iUnion.2 ⟨j, Or.inr ⟨hxi, hj⟩⟩)
    · simp only [g, hji, decide_false, Bool.false_eq_true, ite_false, Set.mem_compl_iff,
        not_not] at hj
      by_cases hxj : x ∈ ξ j
      · exact Or.inr (Set.mem_iUnion₂.2 ⟨j, hji, hxi, hxj⟩)
      · exact Or.inl (Set.mem_iUnion.2 ⟨j, Or.inl ⟨hj, hxj⟩⟩)
  have hδi : ∀ i, (μ (ξ i \ η (g i))).toReal ≤ r * ε' := by
    intro i
    have hnull : μ (⋃ j, ⋃ (_ : j ≠ i), ξ i ∩ ξ j) = 0 :=
      measure_iUnion_null fun j => measure_iUnion_null fun hj => hξ.aedisjoint (Ne.symm hj)
    have h1 : μ (ξ i \ η (g i)) ≤ ∑ j, μ (symmDiff (B j) (ξ j)) :=
      (measure_mono (hsub i)).trans ((measure_union_le _ _).trans
        (by rw [hnull, add_zero]; exact measure_iUnion_fintype_le _ _))
    have h2 : ∑ j, μ (symmDiff (B j) (ξ j)) ≤ ENNReal.ofReal (r * ε') := by
      calc ∑ j, μ (symmDiff (B j) (ξ j)) ≤ ∑ _j : Fin r, ENNReal.ofReal ε' :=
            sum_le_sum fun j _ => (hBε j).le
        _ = ENNReal.ofReal (r * ε') := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans h2)
  set δ := ∑ i, (μ (ξ i \ η (g i))).toReal with hδ_def
  have hδ0 : 0 ≤ δ := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hδle : δ ≤ r * (r * ε') := by
    calc δ ≤ ∑ _i : Fin r, (r * ε' : ℝ) := sum_le_sum fun i _ => hδi i
      _ = r * (r * ε') := by simp
  have hδlt : δ < δ₀ := by
    have h1 : (r : ℝ) * (r * ε') = (r * r) / (r * r + 1) * δ₀ := by
      rw [hε'_def]
      field_simp
    have h2 : (r * r : ℝ) / (r * r + 1) < 1 := (div_lt_one (by positivity)).2 (lt_add_one _)
    have h3 : (r * r : ℝ) / (r * r + 1) * δ₀ < δ₀ := mul_lt_of_lt_one_left hδ₀ h2
    linarith
  have hfδ : f δ < ε := by
    have := hδ₀f δ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ0]; exact hδlt)
    rw [hf0, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  exact ⟨B, hBC, hη, hdisj, (partitionEntropy_join_sub_le hξ hη hg).trans_lt hfδ⟩

end MathlibExt.Dynamics.KolmogorovSinaiWanted
