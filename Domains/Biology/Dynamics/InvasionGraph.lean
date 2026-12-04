/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.SemiflowInvariantMeasures
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Basic.Sign.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# The invasion graph of an ecological community

Hofbauer and Schreiber consider `n` interacting species with densities `x = (x₁, …, xₙ) ≥ 0` and
auxiliary variables `y ∈ Y` (population structure, seasonal forcing, abiotic factors), evolving by

  `dx_i/dt = x_i f_i(z)`,   `dy/dt = g(z)`,   `z = (x, y)`,

on the state space `K = [0, ∞)ⁿ × Y`, with extinction set `K₀ = {z ∈ K | ∏ x_i = 0}`. Here the
auxiliary variables take values in a real normed space `E`, and the dynamics is a continuous
semiflow `Φ` on `K` (a `Flow ℝ≥0 K`) whose orbits solve the equations (`IsSolutionSemiflow`): the
local Lipschitz condition (A1) of the source serves to provide this semiflow, which is taken as a
hypothesis here. The per-capita growth rates `f_i` are assumed continuous on `K`.

For `S ⊆ [n]` the face `F(S) = {z ∈ K | x_j > 0 ↔ j ∈ S}` is invariant
(`IsSolutionSemiflow.preimage_face`). An ergodic measure is an extreme invariant Borel probability
measure of `Φ` (`MathlibExt.Dynamics.Ergodic.IsExtremeInvariant`, the definition of the source).
For an ergodic `μ`, the species support `S(μ)` is the smallest set with `μ(F(S(μ))) = 1`
(`isLeast_speciesSupport`), and the invasion growth rate of species `i` is
`r_i(μ) = ∫ f_i dμ` (`growthRate`).

## Main definitions

* `EcologicalModel`: the per-capita growth rates `f`, the auxiliary field `g` and the set `Y`.
* `EcologicalModel.IsSolutionSemiflow`: a semiflow on `K` whose orbits solve the equations.
* `EcologicalModel.face`, `EcologicalModel.extinctionSet`, `EcologicalModel.speciesSupport`,
  `EcologicalModel.growthRate`.
* `EcologicalModel.HasCompactAttractor`: assumption (A2).
* `EcologicalModel.InvasionRatesNonzero`, `EcologicalModel.InvasionSignsAgree`: assumptions
  (A3a) and (A3b).
* `EcologicalModel.invasionSign`, `EcologicalModel.subcommunities`,
  `EcologicalModel.invasionScheme`, `EcologicalModel.invasionGraph`: the signs `r_i(S)`, the set
  `𝒮` of proper subcommunities, the invasion scheme and the invasion graph.

## Main results

* `EcologicalModel.IsSolutionSemiflow.density_eq`: `x_i(Φ_t z) = x_i(z) exp ∫₀ᵗ f_i(Φ_s z) ds`.
* `EcologicalModel.growthRate_eq_zero_of_mem_speciesSupport`: resident species have zero growth
  rate (Lemma 1 of the source).
* `EcologicalModel.invasionGraph_adj_of_trajectory`: a trajectory in `Γ₀` going from `F(S)` (its
  `α`-limit set) to `F(T)` (its `ω`-limit set), `S ≠ T`, gives an edge `S → T` (Remark 1 and
  Lemma 2 of the source).

## Implementation notes

Lemma 1 is proved without Birkhoff's ergodic theorem: for an invariant probability measure with
`x_i > 0` almost everywhere, `log x_i ∘ Φ_1 - log x_i = ∫₀¹ f_i(Φ_s z) ds` is an integrable
coboundary, whose integral vanishes (`MathlibExt.Dynamics.Ergodic.integral_comp_sub_eq_zero`).
The edge criterion is proved without the ergodic decomposition: the source's limits of empirical
measures are carried by the `α`- or `ω`-limit set, which lies in a single face, so the Bauer
maximum principle (`MathlibExt.Dynamics.Ergodic.exists_isExtremeInvariant_forall_integral_le`)
provides an ergodic measure in that face with the required sign of the growth rate.

## References

* J. Hofbauer and S. J. Schreiber, *Permanence via invasion graphs: incorporating community
  assembly into modern coexistence theory*, J. Math. Biol. 85 (2022) 54, Section 2 (model (1),
  assumptions A1–A3, Lemma 1, the invasion scheme and graph, Remark 1) and Appendix A (Lemma 2).
* S. J. Schreiber, *Criteria for `C^r` robust permanence*, J. Differential Equations 162 (2000),
  400–426, Lemma 5.1.
-/

@[expose] public section

open MeasureTheory Set Filter Topology MathlibExt.Dynamics.Ergodic
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Domains.Biology.Dynamics.InvasionGraph

/-- **Ecological equations with auxiliary variables** (J. Hofbauer and S. J. Schreiber, J. Math.
Biol. 85 (2022) 54, Section 2.1, model (1)). The model of `n` species with densities
`x ∈ [0, ∞)ⁿ` and auxiliary variables `y` in a set `Y` of a real normed space `E` is given by the
per-capita growth rates `f i : (Fin n → ℝ) × E → ℝ` and the auxiliary vector field
`g : (Fin n → ℝ) × E → E`; the equations are `dx_i/dt = x_i f_i(z)`, `dy/dt = g(z)` for
`z = (x, y)` in the state space `K = [0, ∞)ⁿ × Y` (`EcologicalModel.K`). -/
structure EcologicalModel (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The per-capita growth rate `f i z` of species `i` in the state `z = (x, y)`. -/
  f : Fin n → (Fin n → ℝ) × E → ℝ
  /-- The vector field `g z` of the auxiliary variables. -/
  g : (Fin n → ℝ) × E → E
  /-- The set `Y` of auxiliary states. -/
  Y : Set E

namespace EcologicalModel

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : EcologicalModel n E)

/-- The state space `K = [0, ∞)ⁿ × Y`. -/
def K : Set ((Fin n → ℝ) × E) :=
  (univ.pi fun _ => Ici 0) ×ˢ m.Y

/-- The vector field `z ↦ ((x_i f_i(z))_i, g(z))` of the ecological equations. -/
def field (z : (Fin n → ℝ) × E) : (Fin n → ℝ) × E :=
  (fun i => z.1 i * m.f i z, m.g z)

/-- The density `x_i` of species `i` at a state `z ∈ K`. -/
def density (i : Fin n) (z : m.K) : ℝ :=
  (z : (Fin n → ℝ) × E).1 i

/-- **Solution semiflow of the ecological equations.** A continuous semiflow `Φ` on `K` solves
the equations when, for every `z ∈ K`, the curve `s ↦ Φ_s z` (`s ≥ 0`) has derivative
`field (Φ_t z)` within `[0, ∞)` at every `t ≥ 0`; real times are read through
`Real.toNNReal`. -/
def IsSolutionSemiflow (Φ : Flow ℝ≥0 m.K) : Prop :=
  ∀ (z : m.K) (t : ℝ), 0 ≤ t →
    HasDerivWithinAt (fun s : ℝ => ((Φ s.toNNReal z : m.K) : (Fin n → ℝ) × E))
      (m.field (Φ t.toNNReal z)) (Ici 0) t

/-- The face `F(S) = {z ∈ K | x_j > 0 ↔ j ∈ S}` of the species set `S`. -/
def face (S : Finset (Fin n)) : Set m.K :=
  {z | ∀ j, 0 < m.density j z ↔ j ∈ S}

/-- The extinction set `K₀ = {z ∈ K | ∏ x_i = 0}`. -/
def extinctionSet : Set m.K :=
  {z | ∏ i, m.density i z = 0}

theorem density_nonneg (i : Fin n) (z : m.K) : 0 ≤ m.density i z :=
  (z.2.1 i (mem_univ i) : (z : (Fin n → ℝ) × E).1 i ∈ Ici 0)

theorem continuous_density (i : Fin n) : Continuous (m.density i) :=
  (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)

theorem isClosed_extinctionSet : IsClosed m.extinctionSet :=
  isClosed_eq (continuous_finsetProd _ fun i _ => m.continuous_density i) continuous_const

theorem face_univ_inter_extinctionSet : m.face Finset.univ ∩ m.extinctionSet = ∅ := by
  refine eq_empty_of_forall_notMem fun z ⟨hz, hz0⟩ => ?_
  have : 0 < ∏ i, m.density i z :=
    Finset.prod_pos fun i _ => (hz i).2 (Finset.mem_univ i)
  exact this.ne' hz0

variable {m}

section Semiflow

variable {Φ : Flow ℝ≥0 m.K}

theorem continuous_flow_real (z : m.K) : Continuous fun s : ℝ => Φ s.toNNReal z :=
  Φ.continuous continuous_real_toNNReal continuous_const

/-- **Per-capita law.** Along a solution semiflow, with continuous per-capita growth rates,
`x_i(Φ_t z) = x_i(z) exp (∫₀ᵗ f_i(Φ_s z) ds)` for every `t ≥ 0`.

Source: J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Section 2.2 (the
logarithmic form `log (x_i(z.t) / x_i(z)) = ∫₀ᵗ f_i(z.s) ds` in the proof of Lemma 1). -/
theorem IsSolutionSemiflow.density_eq (hΦ : m.IsSolutionSemiflow Φ)
    (hf : ∀ i, Continuous fun z : m.K => m.f i z) (z : m.K) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    m.density i (Φ t.toNNReal z) =
      m.density i z * Real.exp (∫ s in (0 : ℝ)..t, m.f i (Φ s.toNNReal z)) := by
  set u : ℝ → ℝ := fun s => m.density i (Φ s.toNNReal z) with hu
  set F : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, m.f i (Φ r.toNNReal z) with hF
  have hfc : Continuous fun r : ℝ => m.f i (Φ r.toNNReal z) :=
    (hf i).comp (continuous_flow_real z)
  have hFd : ∀ s, HasDerivAt F (m.f i (Φ s.toNNReal z)) s := fun s =>
    (hfc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hud : ∀ s, 0 ≤ s →
      HasDerivWithinAt u (u s * m.f i (Φ s.toNNReal z)) (Ici 0) s := by
    intro s hs
    set L : ((Fin n → ℝ) × E) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) E) with hL
    exact L.hasFDerivAt.comp_hasDerivWithinAt s (hΦ z s hs)
  set w : ℝ → ℝ := fun s => u s * Real.exp (-F s) with hw
  have hwd : ∀ s, 0 ≤ s → HasDerivWithinAt w 0 (Ici 0) s := by
    intro s hs
    have h1 := (hud s hs).mul ((hFd s).neg.exp.hasDerivWithinAt (s := Ici 0))
    convert h1 using 1
    ring
  have hwc : Continuous w :=
    ((m.continuous_density i).comp (continuous_flow_real z)).mul
      (Real.continuous_exp.comp (continuous_neg.comp
        (continuous_iff_continuousAt.2 fun s => (hFd s).continuousAt)))
  have hconst := constant_of_has_deriv_right_zero hwc.continuousOn
    (fun s hs => (hwd s hs.1).mono (Ici_subset_Ici.2 hs.1)) t ⟨ht, le_rfl⟩
  have h0 : w 0 = m.density i z := by
    simp [hw, hu, hF, Real.toNNReal_zero, Φ.map_zero_apply]
  rw [h0] at hconst
  have hexp : u t = m.density i z * Real.exp (F t) := by
    have : u t = w t * Real.exp (F t) := by
      simp only [hw, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [this, hconst]
  exact hexp

theorem IsSolutionSemiflow.density_pos_iff (hΦ : m.IsSolutionSemiflow Φ)
    (hf : ∀ i, Continuous fun z : m.K => m.f i z) (z : m.K) (i : Fin n) (t : ℝ≥0) :
    0 < m.density i (Φ t z) ↔ 0 < m.density i z := by
  have := hΦ.density_eq hf z i t.coe_nonneg
  rw [Real.toNNReal_coe] at this
  rw [this]
  exact ⟨fun h => pos_of_mul_pos_left h (Real.exp_pos _).le,
    fun h => mul_pos h (Real.exp_pos _)⟩

/-- Positivity of each density is preserved by the semiflow, so each face is invariant. -/
theorem IsSolutionSemiflow.preimage_face (hΦ : m.IsSolutionSemiflow Φ)
    (hf : ∀ i, Continuous fun z : m.K => m.f i z) (S : Finset (Fin n)) (t : ℝ≥0) :
    Φ t ⁻¹' m.face S = m.face S := by
  ext z
  simp only [mem_preimage, face, mem_ofPred_eq, hΦ.density_pos_iff hf]

theorem IsSolutionSemiflow.preimage_setOf_density_pos (hΦ : m.IsSolutionSemiflow Φ)
    (hf : ∀ i, Continuous fun z : m.K => m.f i z) (i : Fin n) (t : ℝ≥0) :
    Φ t ⁻¹' {z | 0 < m.density i z} = {z | 0 < m.density i z} := by
  ext z
  simp only [mem_preimage, mem_ofPred_eq, hΦ.density_pos_iff hf]

/-- **Logarithmic per-capita law.** If `x_i(z) > 0`, then
`log x_i(Φ_t z) - log x_i(z) = ∫₀ᵗ f_i(Φ_s z) ds` for every `t ≥ 0`. -/
theorem IsSolutionSemiflow.log_density_sub (hΦ : m.IsSolutionSemiflow Φ)
    (hf : ∀ i, Continuous fun z : m.K => m.f i z) {z : m.K} {i : Fin n}
    (hz : 0 < m.density i z) {t : ℝ} (ht : 0 ≤ t) :
    Real.log (m.density i (Φ t.toNNReal z)) - Real.log (m.density i z) =
      ∫ s in (0 : ℝ)..t, m.f i (Φ s.toNNReal z) := by
  rw [hΦ.density_eq hf z i ht, Real.log_mul hz.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

end Semiflow

section Measure

variable [MeasurableSpace E] [BorelSpace E]

theorem measurableSet_setOf_density_pos (i : Fin n) :
    MeasurableSet {z : m.K | 0 < m.density i z} :=
  measurableSet_lt measurable_const (m.continuous_density i).measurable

theorem measurableSet_face (S : Finset (Fin n)) : MeasurableSet (m.face S) := by
  have : m.face S = ⋂ j, {z | 0 < m.density j z ↔ j ∈ S} := by
    ext z
    simp [face]
  rw [this]
  refine MeasurableSet.iInter fun j => ?_
  by_cases hj : j ∈ S
  · convert m.measurableSet_setOf_density_pos j using 2
    simp [hj]
  · convert (m.measurableSet_setOf_density_pos j).compl using 1
    ext z
    simp [hj]

open scoped Classical in
/-- **Species support of a measure.** For a Borel measure `μ` on `K`, `S(μ)` is the set of
species `j` whose density is positive on a set of positive `μ`-measure:
`S(μ) = {j | μ {z | x_j > 0} ≠ 0}`. -/
noncomputable def speciesSupport (μ : Measure m.K) : Finset (Fin n) :=
  Finset.univ.filter fun j => μ {z | 0 < m.density j z} ≠ 0

omit [BorelSpace E] in
theorem mem_speciesSupport {μ : Measure m.K} {j : Fin n} :
    j ∈ m.speciesSupport μ ↔ μ {z | 0 < m.density j z} ≠ 0 := by
  classical
  simp [speciesSupport]

/-- **Invasion growth rate.** The growth rate of species `i` at a Borel measure `μ` on `K` is
`r_i(μ) = ∫ f_i dμ`, a Bochner integral (`0` when `f_i` is not `μ`-integrable). -/
noncomputable def growthRate (μ : Measure m.K) (i : Fin n) : ℝ :=
  ∫ z, m.f i z ∂μ

/-- A probability measure that gives a face full measure has that face's species set as its
species support. -/
theorem speciesSupport_eq_of_measure_face_eq_one {μ : Measure m.K} [IsProbabilityMeasure μ]
    {S : Finset (Fin n)} (h : μ (m.face S) = 1) : m.speciesSupport μ = S := by
  ext j
  rw [mem_speciesSupport]
  have hc : μ (m.face S)ᶜ = 0 := by rwa [prob_compl_eq_zero_iff (m.measurableSet_face S)]
  constructor
  · intro hj
    by_contra hjS
    exact hj (measure_mono_null
      (show {z | 0 < m.density j z} ⊆ (m.face S)ᶜ from fun z hz hzF => hjS ((hzF j).1 hz)) hc)
  · intro hjS h0
    have hle : μ (m.face S) ≤ μ {z | 0 < m.density j z} := measure_mono fun z hz => (hz j).2 hjS
    rw [h, h0] at hle
    exact one_ne_zero (le_zero_iff.1 hle)

variable {Φ : Flow ℝ≥0 m.K}

/-- **The species support of an ergodic measure.** Along a solution semiflow with continuous
per-capita growth rates, every extreme invariant measure `μ` gives the face `F(S(μ))` full
measure.

Source: J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Section 2.2 (the species
support `S(μ)`, the smallest set with `μ(F(S(μ))) = 1`). -/
theorem measure_face_speciesSupport (hΦ : m.IsSolutionSemiflow Φ)
    (hf : ∀ i, Continuous fun z : m.K => m.f i z) {μ : Measure m.K}
    (hμ : IsExtremeInvariant Φ μ) : μ (m.face (m.speciesSupport μ)) = 1 := by
  have := hμ.isProbabilityMeasure
  have h01 : ∀ j, μ {z | 0 < m.density j z} = 0 ∨ μ {z | 0 < m.density j z} = 1 := fun j =>
    hμ.measure_eq_zero_or_one (m.measurableSet_setOf_density_pos j)
      (hΦ.preimage_setOf_density_pos hf j)
  have hj : ∀ j, ∀ᵐ z ∂μ, (0 < m.density j z ↔ j ∈ m.speciesSupport μ) := by
    intro j
    rcases h01 j with h0 | h1
    · have hj : j ∉ m.speciesSupport μ := by
        rw [mem_speciesSupport, not_not]
        exact h0
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz
      simpa [hj] using hz
    · have hj : j ∈ m.speciesSupport μ := by
        rw [mem_speciesSupport, h1]
        exact one_ne_zero
      have hc : μ {z | 0 < m.density j z}ᶜ = 0 := by
        rw [prob_compl_eq_zero_iff (m.measurableSet_setOf_density_pos j)]
        exact h1
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hc] with z hz
      simpa [hj] using hz
  have hae : ∀ᵐ z ∂μ, z ∈ m.face (m.speciesSupport μ) := by
    filter_upwards [ae_all_iff.2 hj] with z hz using hz
  rw [← prob_compl_eq_zero_iff (m.measurableSet_face _)]
  exact ae_iff.1 hae

/-- **`S(μ)` is the smallest species set whose face has full measure.** For an extreme invariant
measure `μ` of a solution semiflow with continuous per-capita growth rates, `S(μ)` is the least
element of `{S | μ(F(S)) = 1}`; indeed it is the only element.

Source: J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Section 2.2 (definition of
the species support). -/
theorem isLeast_speciesSupport (hΦ : m.IsSolutionSemiflow Φ)
    (hf : ∀ i, Continuous fun z : m.K => m.f i z) {μ : Measure m.K}
    (hμ : IsExtremeInvariant Φ μ) :
    IsLeast {S | μ (m.face S) = 1} (m.speciesSupport μ) := by
  have := hμ.isProbabilityMeasure
  refine ⟨m.measure_face_speciesSupport hΦ hf hμ, fun S hS => ?_⟩
  exact (m.speciesSupport_eq_of_measure_face_eq_one hS).le

/-- **Zero growth rate of a species present almost everywhere.** Let `Φ` be a solution semiflow
with continuous per-capita growth rates and `μ` an invariant Borel probability measure of `Φ`
such that `x_i > 0` `μ`-almost everywhere and `f_i` is `μ`-integrable. Then `r_i(μ) = 0`.

Source: derived here; this is the content of J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85
(2022) 54, Lemma 1, proved there with Birkhoff's ergodic theorem and Poincaré recurrence
(following S. J. Schreiber, J. Differential Equations 162 (2000), 400–426, Lemma 5.1), here with
the vanishing integral of the coboundary `log x_i ∘ Φ_1 - log x_i`. -/
theorem growthRate_eq_zero_of_ae_density_pos (hΦ : m.IsSolutionSemiflow Φ)
    (hf : ∀ i, Continuous fun z : m.K => m.f i z) {μ : Measure m.K} [IsProbabilityMeasure μ]
    (hμ : ∀ t, MeasurePreserving (Φ t) μ μ) {i : Fin n} (hpos : ∀ᵐ z ∂μ, 0 < m.density i z)
    (hint : Integrable (fun z : m.K => m.f i z) μ) : m.growthRate μ i = 0 := by
  set ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1) with hν
  have hνuniv : ν univ = 1 := by
    rw [hν, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_one]
  have : IsProbabilityMeasure ν := ⟨hνuniv⟩
  set H : m.K × ℝ → ℝ := fun p => m.f i (Φ p.2.toNNReal p.1) with hH
  have hHc : Continuous H :=
    (hf i).comp (Φ.continuous (continuous_real_toNNReal.comp continuous_snd) continuous_fst)
  have hcomp : ∀ s : ℝ, ∫ z, ‖H (z, s)‖ ∂μ = ∫ z, ‖m.f i z‖ ∂μ := fun s => by
    have := integral_map (μ := μ) (hμ s.toNNReal).measurable.aemeasurable
      (f := fun z : m.K => ‖m.f i z‖) ((hf i).norm.aestronglyMeasurable)
    rw [(hμ s.toNNReal).map_eq] at this
    exact this.symm
  have hHint : Integrable H (μ.prod ν) := by
    refine (integrable_prod_iff' hHc.aestronglyMeasurable).2 ⟨ae_of_all _ fun s => ?_, ?_⟩
    · exact ((hμ s.toNNReal).integrable_comp (hf i).aestronglyMeasurable).2 hint
    · simp only [hcomp]
      exact integrable_const _
  set φ : m.K → ℝ := fun z => Real.log (m.density i z) with hφ
  have hφm : Measurable φ := Real.measurable_log.comp (m.continuous_density i).measurable
  set G : m.K → ℝ := fun z => ∫ s, H (z, s) ∂ν with hG
  have hGint : Integrable G μ := hHint.integral_prod_left
  have hGeq : ∀ᵐ z ∂μ, φ (Φ 1 z) - φ z = G z := by
    filter_upwards [hpos] with z hz
    have := hΦ.log_density_sub hf hz zero_le_one
    rw [Real.toNNReal_one, intervalIntegral.integral_of_le zero_le_one] at this
    exact this
  have hcob := integral_comp_sub_eq_zero (hμ 1) hφm
    (hGint.congr (hGeq.mono fun z hz => hz.symm))
  rw [integral_congr_ae hGeq] at hcob
  have hswap := integral_integral_swap (f := fun z s => H (z, s)) hHint
  have hinner : ∀ s : ℝ, ∫ z, H (z, s) ∂μ = m.growthRate μ i := fun s => by
    have := integral_map (μ := μ) (hμ s.toNNReal).measurable.aemeasurable
      (f := fun z : m.K => m.f i z) (hf i).aestronglyMeasurable
    rw [(hμ s.toNNReal).map_eq] at this
    exact this.symm
  simp only [hinner, integral_const, smul_eq_mul] at hswap
  rw [show ν.real univ = 1 by simp [Measure.real, hνuniv], one_mul] at hswap
  rw [← hswap]
  exact hcob

/-- **Assumption (A2): dissipativity.** `Γ ⊆ K` is compact and attracts every orbit: every
neighbourhood of `Γ` contains `Φ_t z` for all large `t`, for every `z ∈ K`. -/
def HasCompactAttractor (Φ : Flow ℝ≥0 m.K) (Γ : Set m.K) : Prop :=
  IsCompact Γ ∧ ∀ z, ∀ U ∈ 𝓝ˢ Γ, ∀ᶠ t in atTop, Φ t z ∈ U

/-- **Resident species have zero growth rate.** Let `Φ` be a solution semiflow with continuous
per-capita growth rates and a compact attractor `Γ` (assumption (A2)). For every ergodic measure
`μ` of `Φ` (an extreme invariant Borel probability measure), `r_i(μ) = 0` for every resident
species `i ∈ S(μ)`.

Source: J. Hofbauer and S. J. Schreiber, *Permanence via invasion graphs*, J. Math. Biol. 85
(2022) 54, Lemma 1. -/
theorem growthRate_eq_zero_of_mem_speciesSupport (hΦ : m.IsSolutionSemiflow Φ)
    (hf : ∀ i, Continuous fun z : m.K => m.f i z) {Γ : Set m.K}
    (hΓ : m.HasCompactAttractor Φ Γ) {μ : Measure m.K} (hμ : IsExtremeInvariant Φ μ)
    {i : Fin n} (hi : i ∈ m.speciesSupport μ) : m.growthRate μ i = 0 := by
  have := hμ.isProbabilityMeasure
  have hpos1 : μ {z | 0 < m.density i z} = 1 := by
    rcases hμ.measure_eq_zero_or_one (m.measurableSet_setOf_density_pos i)
      (hΦ.preimage_setOf_density_pos hf i) with h0 | h1
    · exact absurd h0 (mem_speciesSupport.1 hi)
    · exact h1
  have hpos : ∀ᵐ z ∂μ, 0 < m.density i z := by
    have hc : μ {z | 0 < m.density i z}ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff (m.measurableSet_setOf_density_pos i)]
      exact hpos1
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hc] with z hz
    simpa using hz
  have hΓ1 : μ Γ = 1 := measure_eq_one_of_forall_eventually_mem (Φ := Φ) hΓ.1.isClosed hΓ.2
    hμ.measurePreserving
  have hΓae : ∀ᵐ z ∂μ, z ∈ Γ := by
    have hc : μ Γᶜ = 0 := by rw [prob_compl_eq_zero_iff hΓ.1.measurableSet]; exact hΓ1
    exact measure_eq_zero_iff_ae_notMem.1 hc |>.mono fun z hz => by simpa using hz
  obtain ⟨C, hC⟩ := hΓ.1.exists_bound_of_continuousOn (hf i).continuousOn
  have hint : Integrable (fun z : m.K => m.f i z) μ :=
    (integrable_const C).mono' (hf i).aestronglyMeasurable (hΓae.mono fun z hz => hC z hz)
  exact m.growthRate_eq_zero_of_ae_density_pos hΦ hf hμ.measurePreserving hpos hint

end Measure

end EcologicalModel

end Domains.Biology.Dynamics.InvasionGraph
