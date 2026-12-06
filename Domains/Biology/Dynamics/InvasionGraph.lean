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
import Mathlib.Topology.TietzeExtension
import MathlibExt.Dynamics.LaSalle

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

For `S ⊆ [n]` let `F(S) = {z ∈ K | x_j > 0 ↔ j ∈ S}` (`face`); along a solution semiflow with
continuous per-capita growth rates every `F(S)` is invariant (`IsSolutionSemiflow.preimage_face`).
An ergodic measure is an extreme invariant Borel probability measure of `Φ`
(`MathlibExt.Dynamics.Ergodic.IsExtremeInvariant`, the definition of the source). The species
support `S(μ)` of a measure is the set of species present on a set of positive measure
(`speciesSupport`); for an ergodic `μ` of a solution semiflow with continuous per-capita growth
rates it is the smallest set with `μ(F(S(μ))) = 1` (`isLeast_speciesSupport`). The growth rate of
species `i` at `μ` is `r_i(μ) = ∫ f_i dμ` (`growthRate`).

## Main definitions

* `EcologicalModel`: the per-capita growth rates `f`, the auxiliary field `g` and the set `Y`.
* `EcologicalModel.K`, `EcologicalModel.field`, `EcologicalModel.density`,
  `EcologicalModel.face`, `EcologicalModel.extinctionSet`: the state space `K`, the vector field
  of the equations, the densities `x_i`, the faces `F(S)` and the extinction set `K₀`.
* `EcologicalModel.IsSolutionSemiflow`: a semiflow on `K` whose orbits solve the equations.
* `EcologicalModel.speciesSupport`, `EcologicalModel.growthRate`: the species support `S(μ)` and
  the growth rates `r_i(μ)`.
* `EcologicalModel.HasCompactAttractor`: assumption (A2).
* `EcologicalModel.InvasionRatesNonzero`, `EcologicalModel.InvasionSignsAgree`: assumptions
  (A3a) and (A3b).
* `EcologicalModel.invasionSign`, `EcologicalModel.subcommunities`,
  `EcologicalModel.invasionScheme`, `EcologicalModel.invasionGraph`: the signs `r_i(S)`, the set
  `𝒮` of proper subcommunities, the invasion scheme and the invasion graph.

## Main results

All results assume a solution semiflow `Φ` with continuous per-capita growth rates.

* `EcologicalModel.IsSolutionSemiflow.density_eq`: `x_i(Φ_t z) = x_i(z) exp ∫₀ᵗ f_i(Φ_s z) ds`
  for `t ≥ 0`.
* `EcologicalModel.isLeast_speciesSupport`: for an ergodic `μ`, `S(μ)` is the smallest `S` with
  `μ(F(S)) = 1`.
* `EcologicalModel.growthRate_eq_zero_of_ae_density_pos`: `r_i(μ) = 0` for an invariant
  probability measure `μ` with `x_i > 0` almost everywhere and `f_i` integrable.
* `EcologicalModel.growthRate_eq_zero_of_mem_speciesSupport`: under (A2), resident species have
  zero growth rate at every ergodic measure (Lemma 1 of the source).
* `EcologicalModel.invasionSign_eq`: under (A3b), `r_i(S(μ)) = sgn r_i(μ)` for every ergodic `μ`.
* `EcologicalModel.empty_mem_subcommunities`: under (A2), for `n ≥ 1` and nonempty `Y`, `∅ ∈ 𝒮`.
* `EcologicalModel.invasionGraph_adj_of_trajectory`: under (A3a) for a compact `Γ` and (A3b), a
  complete trajectory in `Γ₀` whose `α`-limit set lies in `F(S)` and whose `ω`-limit set lies in
  `F(T)`, `T ≠ S`, gives an edge `S → T` between proper subcommunities (Remark 1 and Lemma 2 of
  the source).

## Implementation notes

Lemma 1 is proved without Birkhoff's ergodic theorem: for an invariant probability measure `μ`
with `x_i > 0` almost everywhere and `f_i` `μ`-integrable,
`log x_i ∘ Φ_1 - log x_i = ∫₀¹ f_i(Φ_s z) ds` is an integrable coboundary, whose integral vanishes
(`MathlibExt.Dynamics.Ergodic.integral_coboundary_eq_zero`).
The edge criterion is proved without the ergodic decomposition: the source's limits of empirical
measures are carried by the `α`- or `ω`-limit set, which lies in a single face, so the Bauer
maximum principle (`MathlibExt.Dynamics.Ergodic.exists_isExtremeInvariant_forall_integral_le`)
provides an ergodic measure in that face with the required sign of the growth rate.

## References

* J. Hofbauer and S. J. Schreiber, *Permanence via invasion graphs: incorporating community
  assembly into modern coexistence theory*, J. Math. Biol. 85 (2022) 54, Section 2 (model (1),
  assumptions A1–A3, Lemma 1, the invasion scheme and graph, Remark 1) and Appendix A (Lemma 2).
-/

@[expose] public section

open MeasureTheory Set Filter Topology MathlibExt.Dynamics.Ergodic
open scoped NNReal ENNReal BoundedContinuousFunction omegaLimit

namespace Domains.Biology.Dynamics.InvasionGraph

/-- **Ecological equations with auxiliary variables.** The data of the ecological equations for
`n` species with densities `x ∈ [0, ∞)ⁿ` and auxiliary variables `y` in a set `Y` of a real
normed space `E`: the per-capita growth rates `f i : (Fin n → ℝ) × E → ℝ` and the auxiliary vector
field `g : (Fin n → ℝ) × E → E`, for the equations `dx_i/dt = x_i f_i(z)`, `dy/dt = g(z)` on the
state space `K = [0, ∞)ⁿ × Y` (`EcologicalModel.K`), `z = (x, y)`. The structure records `f`, `g`
and `Y`; `EcologicalModel.IsSolutionSemiflow` says when a semiflow on `K` solves the equations.

Source: J. Hofbauer and S. J. Schreiber, *Permanence via invasion graphs*, J. Math. Biol. 85
(2022) 54, Section 2.1, model (1), where `E = ℝ^m` and `Y` is compact. -/
structure EcologicalModel (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The per-capita growth rate `f i z` of species `i` in the state `z = (x, y)`. -/
  f : Fin n → (Fin n → ℝ) × E → ℝ
  /-- The vector field `g z` of the auxiliary variables. -/
  g : (Fin n → ℝ) × E → E
  /-- The set `Y` of auxiliary states. -/
  Y : Set E

namespace EcologicalModel

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : EcologicalModel n E)

/-- **State space of the ecological equations.** `K = [0, ∞)ⁿ × Y`: the states `z = (x, y)` with
`x : Fin n → ℝ` having nonnegative coordinates and `y ∈ Y`, as a subset of `(Fin n → ℝ) × E`.

Source: J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Section 2.1 (the state
space `K = [0, ∞)ⁿ × Y`). -/
def K : Set ((Fin n → ℝ) × E) :=
  (univ.pi fun _ => Ici 0) ×ˢ m.Y

/-- **Vector field of the ecological equations.** The right-hand side of the equations
`dx_i/dt = x_i f_i(z)`, `dy/dt = g(z)`: for `z = (x, y)` in `(Fin n → ℝ) × E`,
`field z = ((x_i f_i(z))_i, g(z))`.

Source: J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Section 2.1, model (1). -/
def field (z : (Fin n → ℝ) × E) : (Fin n → ℝ) × E :=
  (fun i => z.1 i * m.f i z, m.g z)

/-- **Species density in the ecological state space.** The density `x_i` of species `i` at a
state `z = (x, y) ∈ K`.

Source: J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Section 2.1, model (1)
(the densities `x_i` of the species `i ∈ [n]`). -/
def density (i : Fin n) (z : m.K) : ℝ :=
  (z : (Fin n → ℝ) × E).1 i

/-- **Solution semiflow of the ecological equations.** A continuous semiflow `Φ` on
`K = [0, ∞)ⁿ × Y` (a `Flow ℝ≥0 K`) solves the ecological equations when, for every `z ∈ K`, the
curve `s ↦ Φ_s z` has derivative `((x_i f_i(Φ_t z))_i, g(Φ_t z))` within `[0, ∞)` at every
`t ≥ 0`; real times `s` are read as `Real.toNNReal s`.

Source: J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Section 2.1 (the solutions
`z.t` of model (1), which exist and are unique by assumption A1). -/
def IsSolutionSemiflow (Φ : Flow ℝ≥0 m.K) : Prop :=
  ∀ (z : m.K) (t : ℝ), 0 ≤ t →
    HasDerivWithinAt (fun s : ℝ => ((Φ s.toNNReal z : m.K) : (Fin n → ℝ) × E))
      (m.field (Φ t.toNNReal z)) (Ici 0) t

/-- **Face of a species set in the ecological state space.** For `S ⊆ [n]`,
`F(S) = {z ∈ K | x_j > 0 ↔ j ∈ S}`: the states at which exactly the species of `S` have positive
density.

Source: J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Section 2.2 (the open face
`F(S)` of `K`). -/
def face (S : Finset (Fin n)) : Set m.K :=
  {z | ∀ j, 0 < m.density j z ↔ j ∈ S}

/-- **Extinction set of the ecological equations.** `K₀ = {z ∈ K | ∏ x_i = 0}`: the states at
which the density of at least one species is zero.

Source: J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Section 2.1 (the extinction
set `K₀`). -/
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

/-- **Per-capita law of the ecological equations.** Along a solution semiflow `Φ` with continuous
per-capita growth rates, `x_i(Φ_t z) = x_i(z) exp (∫₀ᵗ f_i(Φ_s z) ds)` for every `z ∈ K` and
every `t ≥ 0`.

Source: J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Section 2.2 (the
logarithmic form `log (x_i(z.t) / x_i(z)) = ∫₀ᵗ f_i(z.s) ds` in the proof of Lemma 1). -/
theorem IsSolutionSemiflow.density_eq (hΦ : m.IsSolutionSemiflow Φ)
    (hf : ∀ i, Continuous fun z : m.K => m.f i z) (z : m.K) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    m.density i (Φ t.toNNReal z) =
      m.density i z * Real.exp (∫ s in (0 : ℝ)..t, m.f i (Φ s.toNNReal z)) := by
  set u : ℝ → ℝ := fun s => m.density i (Φ s.toNNReal z) with hu
  set F : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, m.f i (Φ r.toNNReal z) with hF
  have hfc : Continuous fun r : ℝ => m.f i (Φ r.toNNReal z) :=
    (hf i).comp (continuous_flow_toNNReal Φ z)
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
    ((m.continuous_density i).comp (continuous_flow_toNNReal Φ z)).mul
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

/- Positivity of each density is preserved by the semiflow, so each face is invariant. -/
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

/- **Logarithmic per-capita law.** If `x_i(z) > 0`, then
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
/-- **Species support of a measure on the ecological state space.** For a Borel measure `μ` on
`K = [0, ∞)ⁿ × Y`, `S(μ)` is the set of species `j` whose density is positive on a set of positive
`μ`-measure: `S(μ) = {j | μ {z | x_j > 0} ≠ 0}`.

Source: J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Section 2.2, which defines
`S(μ)`, for ergodic `μ`, as the smallest set with `μ(F(S(μ))) = 1`; see `isLeast_speciesSupport`.
-/
noncomputable def speciesSupport (μ : Measure m.K) : Finset (Fin n) :=
  Finset.univ.filter fun j => μ {z | 0 < m.density j z} ≠ 0

omit [BorelSpace E] in
theorem mem_speciesSupport {μ : Measure m.K} {j : Fin n} :
    j ∈ m.speciesSupport μ ↔ μ {z | 0 < m.density j z} ≠ 0 := by
  classical
  simp [speciesSupport]

/-- **Invasion growth rate in the ecological equations.** The growth rate of species `i` at a
Borel measure `μ` on `K` is `r_i(μ) = ∫ f_i dμ`, a Bochner integral (`0` when `f_i` is not
`μ`-integrable).

Source: J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Section 2.2 (the invasion
growth rate `r_i(μ)` at an ergodic measure `μ`). -/
noncomputable def growthRate (μ : Measure m.K) (i : Fin n) : ℝ :=
  ∫ z, m.f i z ∂μ

/- A probability measure that gives a face full measure has that face's species set as its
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

/- Along a solution semiflow with continuous per-capita growth rates, every extreme invariant
measure `μ` gives the face `F(S(μ))` full measure. -/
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

/-- **The species support of an ergodic measure of the ecological equations.** For an extreme
invariant measure `μ` of a solution semiflow with continuous per-capita growth rates, `S(μ)` is the
least element of `{S ⊆ [n] | μ(F(S)) = 1}`, where `F(S) = {z ∈ K | x_j > 0 ↔ j ∈ S}`.

Source: J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Section 2.2 (definition of
the species support `S(μ)` as the smallest set with `μ(F(S(μ))) = 1`). -/
theorem isLeast_speciesSupport (hΦ : m.IsSolutionSemiflow Φ)
    (hf : ∀ i, Continuous fun z : m.K => m.f i z) {μ : Measure m.K}
    (hμ : IsExtremeInvariant Φ μ) :
    IsLeast {S | μ (m.face S) = 1} (m.speciesSupport μ) := by
  have := hμ.isProbabilityMeasure
  refine ⟨m.measure_face_speciesSupport hΦ hf hμ, fun S hS => ?_⟩
  exact (m.speciesSupport_eq_of_measure_face_eq_one hS).le

/-- **Zero growth rate in the ecological equations of a species present almost everywhere.** Let
`Φ` be a solution semiflow with continuous per-capita growth rates and `μ` an invariant Borel
probability measure of `Φ` such that `x_i > 0` `μ`-almost everywhere and `f_i` is `μ`-integrable.
Then `r_i(μ) = 0`.

Source: derived here. It contains J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54,
Lemma 1 (see `growthRate_eq_zero_of_mem_speciesSupport`), which is proved there with Birkhoff's
ergodic theorem and Poincaré recurrence; here the coboundary `log x_i ∘ Φ_1 - log x_i` is
integrable and has integral zero. -/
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
  have hcob := integral_coboundary_eq_zero (hμ 1) hφm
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

/-- **Assumption (A2) for the ecological equations: a compact attractor.** `Γ ⊆ K` is compact and
attracts every orbit of `Φ`: for every `z ∈ K`, every neighbourhood of `Γ` contains `Φ_t z` for
all large `t`.

Source: J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Section 2.1, assumption A2
(a compact attractor `Γ ⊂ K` with `dist(z.t, Γ) → 0` for all `z ∈ K`). -/
def HasCompactAttractor (Φ : Flow ℝ≥0 m.K) (Γ : Set m.K) : Prop :=
  IsCompact Γ ∧ ∀ z, ∀ U ∈ 𝓝ˢ Γ, ∀ᶠ t in atTop, Φ t z ∈ U

/-- **Resident species have zero growth rate in the ecological equations.** Let `Φ` be a solution
semiflow with continuous per-capita growth rates and a compact attractor `Γ` (assumption (A2)).
For every ergodic measure `μ` of `Φ` (an extreme invariant Borel probability measure),
`r_i(μ) = 0` for every resident species `i ∈ S(μ)`.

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

section Scheme

variable [MeasurableSpace E] [BorelSpace E] (Φ : Flow ℝ≥0 m.K)

/-- **Assumption (A3a) for the ecological equations.** For every ergodic measure `μ` of `Φ` (an
extreme invariant Borel probability measure) with `μ(Γ₀) = 1`, where `Γ₀ = Γ ∩ K₀` and
`K₀ = {z ∈ K | ∏ x_i = 0}`, the growth rate `r_j(μ)` is nonzero for every species `j ∉ S(μ)`.

Source: J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Section 2.2, assumption A3a.
-/
def InvasionRatesNonzero (Γ : Set m.K) : Prop :=
  ∀ μ, IsExtremeInvariant Φ μ → μ (Γ ∩ m.extinctionSet) = 1 →
    ∀ j ∉ m.speciesSupport μ, m.growthRate μ j ≠ 0

/-- **Assumption (A3b) for the ecological equations.** Any two ergodic measures `μ, ν` of `Φ` with
the same species support give every species growth rates of the same sign:
`sgn r_j(μ) = sgn r_j(ν)`.

Source: J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Section 2.2, assumption A3b.
-/
def InvasionSignsAgree : Prop :=
  ∀ μ ν, IsExtremeInvariant Φ μ → IsExtremeInvariant Φ ν →
    m.speciesSupport μ = m.speciesSupport ν →
      ∀ j, SignType.sign (m.growthRate μ j) = SignType.sign (m.growthRate ν j)

open scoped Classical in
/-- **Invasion sign of a species set in the ecological equations.** `r_i(S)` is the sign of
`r_i(μ)` for an ergodic measure `μ` of `Φ` with species support `S`, chosen with
`Classical.choose`, and `0` when no ergodic measure has species support `S`.

Source: J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Section 2.2
(`r_i(S) = sgn r_i(μ)` for `S = S(μ)`). -/
noncomputable def invasionSign (i : Fin n) (S : Finset (Fin n)) : SignType :=
  if h : ∃ μ, IsExtremeInvariant Φ μ ∧ m.speciesSupport μ = S then
    SignType.sign (m.growthRate h.choose i)
  else 0

/-- **Proper subcommunities of the ecological equations.** `𝒮` is the set of species sets
`S ≠ [n]` that are the species support of some ergodic measure of `Φ`.

Source: J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Section 2.2 (the set of
subcommunities). -/
def subcommunities : Set (Finset (Fin n)) :=
  {S | S ≠ Finset.univ ∧ ∃ μ, IsExtremeInvariant Φ μ ∧ m.speciesSupport μ = S}

/-- **Invasion scheme of the ecological equations.** The sign table `(r_i(S))_{S ∈ 𝒮, i ∈ [n]}`
of the invasion signs of the species at the proper subcommunities.

Source: J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Section 2.2 (the invasion
scheme). -/
noncomputable def invasionScheme (S : m.subcommunities Φ) (i : Fin n) : SignType :=
  m.invasionSign Φ i S

/-- **Invasion graph of the ecological equations.** The directed graph on the proper
subcommunities `𝒮` with an edge `S → T` iff `S ≠ T`, `r_j(S) > 0` for every `j ∈ T \ S`, and
`r_i(T) < 0` for every `i ∈ S \ T`.

Source: J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Section 2.2 (the invasion
graph). -/
noncomputable def invasionGraph : Digraph (m.subcommunities Φ) where
  Adj S T := (S : Finset (Fin n)) ≠ T ∧
    (∀ j ∈ (T : Finset (Fin n)) \ S, 0 < m.invasionSign Φ j S) ∧
    ∀ i ∈ (S : Finset (Fin n)) \ T, m.invasionSign Φ i T < 0

variable {Φ}

omit [BorelSpace E] in
/-- **The invasion sign in the ecological equations is well defined.** Under (A3b),
`r_i(S(μ)) = sgn r_i(μ)` for every ergodic measure `μ` and every species `i`.

Source: J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Section 2.2 ("In light of
assumption A3, we can uniquely define `r_i(S) = sgn r_i(μ)` if `S = S(μ)`"). -/
theorem invasionSign_eq (hA3b : m.InvasionSignsAgree Φ) {μ : Measure m.K}
    (hμ : IsExtremeInvariant Φ μ) (i : Fin n) :
    m.invasionSign Φ i (m.speciesSupport μ) = SignType.sign (m.growthRate μ i) := by
  have h : ∃ ν, IsExtremeInvariant Φ ν ∧ m.speciesSupport ν = m.speciesSupport μ := ⟨μ, hμ, rfl⟩
  rw [invasionSign, dite_eq_left_of_eq_true (eq_true h)]
  exact hA3b _ _ h.choose_spec.1 hμ h.choose_spec.2 i

omit [MeasurableSpace E] [BorelSpace E] in
theorem isClosed_face_empty : IsClosed (m.face ∅) := by
  have : m.face ∅ = ⋂ j, {z | m.density j z ≤ 0} := by
    ext z
    simp [face]
  rw [this]
  exact isClosed_iInter fun j => isClosed_le (m.continuous_density j) continuous_const

/-- **The empty community is a subcommunity of the ecological equations.** Let `n ≥ 1`, `Y` be
nonempty, and `Φ` a solution semiflow with continuous per-capita growth rates and a compact
attractor `Γ` (assumption (A2)). Then some ergodic measure of `Φ` has empty species support, so
`∅ ∈ 𝒮`.

Source: J. Hofbauer and S. J. Schreiber, J. Math. Biol. 85 (2022) 54, Section 2.2 ("`𝒮` isn't
empty as it always contains the empty community `∅ ⊂ [n]`"). -/
theorem empty_mem_subcommunities (hn : 0 < n) (hY : m.Y.Nonempty) (hΦ : m.IsSolutionSemiflow Φ)
    (hf : ∀ i, Continuous fun z : m.K => m.f i z) {Γ : Set m.K}
    (hΓ : m.HasCompactAttractor Φ Γ) : ∅ ∈ m.subcommunities Φ := by
  obtain ⟨y₀, hy₀⟩ := hY
  set z₀ : m.K := ⟨(0, y₀), fun i _ => (le_refl (0 : ℝ) : (0 : ℝ) ∈ Ici 0), hy₀⟩ with hz₀
  have hz₀F : z₀ ∈ m.face ∅ := fun j => by simp [hz₀, density]
  have horbit : ∀ t, Φ t z₀ ∈ m.face ∅ := fun t => by
    rw [← hΦ.preimage_face hf ∅ t] at hz₀F
    exact hz₀F
  set A := ω⁺ Φ {z₀} with hA
  have hAne : A.Nonempty := nonempty_omegaLimit_of_forall_eventually_mem Φ hΓ.1 (hΓ.2 z₀)
  have hAΓ : A ⊆ Γ := omegaLimit_subset_of_forall_eventually_mem Φ hΓ.1.isClosed (hΓ.2 z₀)
  have hAc : IsCompact A := hΓ.1.of_isClosed_subset (isClosed_omegaLimit _ _ _) hAΓ
  have hAF : A ⊆ m.face ∅ :=
    Flow.omegaLimit_singleton_subset_of_isClosed Φ m.isClosed_face_empty horbit
  have hmaps : ∀ t, MapsTo (Φ t) A A :=
    Flow.isInvariant_omegaLimit atTop Φ {z₀} fun t =>
      tendsto_atTop_mono (fun a => le_add_self) tendsto_id
  obtain ⟨μ, hμ, hμA⟩ := exists_mem_invariantProbabilityMeasures_of_mapsTo Φ hAc hAne hmaps
  obtain ⟨ν, hν, hνA, -⟩ :=
    exists_isExtremeInvariant_forall_integral_le (fun t => Φ.continuous_toFun t) hAc hμ hμA 0
  have := hν.isProbabilityMeasure
  have hνF : ν (m.face ∅) = 1 := le_antisymm prob_le_one (hνA ▸ measure_mono hAF)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ⟨(Finset.univ_nonempty (α := Fin n)).ne_empty.symm, ν, hν,
    m.speciesSupport_eq_of_measure_face_eq_one hνF⟩

omit [BorelSpace E] in
theorem invasionGraph_adj_iff {S T : m.subcommunities Φ} :
    (m.invasionGraph Φ).Adj S T ↔ (S : Finset (Fin n)) ≠ T ∧
      (∀ j ∈ (T : Finset (Fin n)) \ S, 0 < m.invasionSign Φ j S) ∧
      ∀ i ∈ (S : Finset (Fin n)) \ T, m.invasionSign Φ i T < 0 :=
  Iff.rfl

/- From an invariant probability measure carried by a compact set `A` inside a face `F(S)` and
inside `Γ₀`, the Bauer maximum principle gives an ergodic measure with species support `S`,
carried by `A` and by `Γ₀`, that does at least as well for a given bounded continuous function. -/
private theorem exists_ergodic_of_invariant {Γ₀ A : Set m.K} (hA : IsCompact A) (hAΓ : A ⊆ Γ₀)
    {S : Finset (Fin n)} (hAS : A ⊆ m.face S) {η : Measure m.K}
    (hη : η ∈ invariantProbabilityMeasures Φ) (hηA : η A = 1) (g : m.K →ᵇ ℝ) :
    ∃ ν, IsExtremeInvariant Φ ν ∧ m.speciesSupport ν = S ∧ ν Γ₀ = 1 ∧ (∀ᵐ z ∂ν, z ∈ A) ∧
      ∫ x, g x ∂η ≤ ∫ x, g x ∂ν := by
  obtain ⟨ν, hν, hνA, hνg⟩ :=
    exists_isExtremeInvariant_forall_integral_le (fun t => Φ.continuous_toFun t) hA hη hηA g
  have := hν.isProbabilityMeasure
  have hle : ∀ {B : Set m.K}, A ⊆ B → ν B = 1 := fun hAB =>
    le_antisymm prob_le_one (hνA ▸ measure_mono hAB)
  refine ⟨ν, hν, m.speciesSupport_eq_of_measure_face_eq_one (hle hAS), hle hAΓ, ?_,
    hνg η hη hηA⟩
  have hc : ν Aᶜ = 0 := by rw [prob_compl_eq_zero_iff hA.measurableSet]; exact hνA
  exact measure_eq_zero_iff_ae_notMem.1 hc |>.mono fun z hz => by simpa using hz

/-- **Community transitions are edges of the invasion graph of the ecological equations.** Let
`Φ` be a solution semiflow with continuous per-capita growth rates, `Γ ⊆ K` compact, and assume
(A3a) for `Γ` and (A3b). Let `γ : ℝ → K` be a complete trajectory of `Φ` (`γ (s + t) = Φ_t (γ s)`
for all real `s` and `t ≥ 0`) lying in `Γ₀ = Γ ∩ K₀`, whose `α`-limit set (the cluster points of
`γ` at `-∞`) lies in `F(S)` and whose `ω`-limit set (the cluster points at `+∞`) lies in `F(T)`,
with `T ≠ S`. Then `S` and `T` are proper subcommunities and `S → T` is an edge of the invasion
graph.

Source: J. Hofbauer and S. J. Schreiber, *Permanence via invasion graphs*, J. Math. Biol. 85
(2022) 54, Remark 1 and Appendix A, Lemma 2. -/
theorem invasionGraph_adj_of_trajectory (hΦ : m.IsSolutionSemiflow Φ)
    (hf : ∀ i, Continuous fun z : m.K => m.f i z) {Γ : Set m.K} (hΓ : IsCompact Γ)
    (hA3a : m.InvasionRatesNonzero Φ Γ) (hA3b : m.InvasionSignsAgree Φ) {γ : ℝ → m.K}
    (hγ : ∀ (s : ℝ) (t : ℝ≥0), γ (s + t) = Φ t (γ s))
    (hγΓ : ∀ s, γ s ∈ Γ ∩ m.extinctionSet) {S T : Finset (Fin n)}
    (hα : ∀ p, MapClusterPt p atBot γ → p ∈ m.face S)
    (hω : ∀ p, MapClusterPt p atTop γ → p ∈ m.face T) (hST : S ≠ T) :
    ∃ (hS : S ∈ m.subcommunities Φ) (hT : T ∈ m.subcommunities Φ),
      (m.invasionGraph Φ).Adj ⟨S, hS⟩ ⟨T, hT⟩ := by
  classical
  set Γ₀ := Γ ∩ m.extinctionSet with hΓ₀def
  have hΓ₀ : IsCompact Γ₀ := hΓ.inter_right m.isClosed_extinctionSet
  -- by the Tietze extension theorem, each `f_i` agrees on `Γ₀` with a bounded continuous function
  have hext : ∀ i, ∃ g : m.K →ᵇ ℝ, ∀ z ∈ Γ₀, g z = m.f i z := fun i => by
    have := isCompact_iff_compactSpace.1 hΓ₀
    obtain ⟨g, -, hg⟩ := BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed
      (BoundedContinuousFunction.mkOfCompact
        ⟨fun z : Γ₀ => m.f i z, (hf i).comp continuous_subtype_val⟩) hΓ₀.isClosed
    exact ⟨g, fun z hz => by simpa using DFunLike.congr_fun hg ⟨z, hz⟩⟩
  set Aα := {p | MapClusterPt p atBot γ} with hAα
  set Aω := {p | MapClusterPt p atTop γ} with hAω
  have hAαΓ : Aα ⊆ Γ₀ := fun p hp =>
    hΓ₀.isClosed.mem_of_mapClusterPt hp (Eventually.of_forall hγΓ)
  have hAωΓ : Aω ⊆ Γ₀ := fun p hp =>
    hΓ₀.isClosed.mem_of_mapClusterPt hp (Eventually.of_forall hγΓ)
  have hAαc : IsCompact Aα := hΓ₀.of_isClosed_subset isClosed_setOfPred_clusterPt hAαΓ
  have hAωc : IsCompact Aω := hΓ₀.of_isClosed_subset isClosed_setOfPred_clusterPt hAωΓ
  obtain ⟨ηα, hηα, hηαA, hηαg⟩ :=
    exists_mem_invariantProbabilityMeasures_alphaLimit Φ hγ hΓ₀ fun s _ => hγΓ s
  obtain ⟨ηω, hηω, hηωA, hηωg⟩ :=
    exists_mem_invariantProbabilityMeasures_omegaLimit Φ hγ hΓ₀ fun s _ => hγΓ s
  have := hηα.2
  have := hηω.2
  have hAαne : Aα.Nonempty := nonempty_of_measure_ne_zero (hηαA ▸ one_ne_zero)
  have hAωne : Aω.Nonempty := nonempty_of_measure_ne_zero (hηωA ▸ one_ne_zero)
  -- the sign pattern of the densities is constant along the trajectory
  have hpat : ∀ j s, 0 < m.density j (γ s) ↔ 0 < m.density j (γ 0) := by
    intro j s
    rcases le_or_gt 0 s with hs | hs
    · have h := hγ 0 s.toNNReal
      rw [Real.coe_toNNReal _ hs, zero_add] at h
      rw [h, hΦ.density_pos_iff hf]
    · have h := hγ s (-s).toNNReal
      rw [Real.coe_toNNReal _ (by linarith), add_neg_cancel] at h
      rw [h, hΦ.density_pos_iff hf]
  -- species of the limit faces are present along the trajectory
  have hpresent : ∀ {A : Set m.K} {F : Filter ℝ} {R : Finset (Fin n)},
      A = {p | MapClusterPt p F γ} → A.Nonempty → (∀ p ∈ A, p ∈ m.face R) →
        ∀ j ∈ R, 0 < m.density j (γ 0) := by
    intro A F R hA hne hR j hj
    obtain ⟨p, hp⟩ := hne
    have hpj : 0 < m.density j p := ((hR p hp) j).2 hj
    by_contra h0
    have hzero : ∀ s, m.density j (γ s) = 0 := fun s =>
      le_antisymm (not_lt.1 fun h => h0 ((hpat j s).1 h)) (m.density_nonneg j (γ s))
    have hcl : IsClosed {z : m.K | m.density j z = 0} :=
      isClosed_eq (m.continuous_density j) continuous_const
    rw [hA] at hp
    have := hcl.mem_of_mapClusterPt hp (Eventually.of_forall hzero)
    exact hpj.ne' this
  have hSpres := hpresent hAα hAαne fun p hp => hα p hp
  have hTpres := hpresent hAω hAωne fun p hp => hω p hp
  -- an upper bound for each density on `Γ₀`
  have hbound : ∀ j, ∃ M, ∀ s, m.density j (γ s) ≤ M := fun j => by
    obtain ⟨M, hM⟩ := hΓ₀.exists_bound_of_continuousOn (m.continuous_density j).continuousOn
    exact ⟨M, fun s => (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hM _ (hγΓ s))⟩
  -- the limit faces are proper subcommunities
  have hface_ne : ∀ {A : Set m.K} {R : Finset (Fin n)}, A.Nonempty → A ⊆ Γ₀ →
      (∀ p ∈ A, p ∈ m.face R) → R ≠ Finset.univ := by
    rintro A R ⟨p, hp⟩ hAΓ hR rfl
    have : p ∈ m.face Finset.univ ∩ m.extinctionSet := ⟨hR p hp, (hAΓ hp).2⟩
    rw [m.face_univ_inter_extinctionSet] at this
    exact this
  have hSsub : S ∈ m.subcommunities Φ := by
    obtain ⟨ν, hν, hνS, -⟩ := exists_ergodic_of_invariant hAαc hAαΓ (fun p hp => hα p hp) hηα
      hηαA 0
    exact ⟨hface_ne hAαne hAαΓ fun p hp => hα p hp, ν, hν, hνS⟩
  have hTsub : T ∈ m.subcommunities Φ := by
    obtain ⟨ν, hν, hνT, -⟩ := exists_ergodic_of_invariant hAωc hAωΓ (fun p hp => hω p hp) hηω
      hηωA 0
    exact ⟨hface_ne hAωne hAωΓ fun p hp => hω p hp, ν, hν, hνT⟩
  refine ⟨hSsub, hTsub, hST, fun j hj => ?_, fun i hi => ?_⟩
  · -- species gained can invade `S`
    obtain ⟨hjT, hjS⟩ := Finset.mem_sdiff.1 hj
    have hj0 : 0 < m.density j (γ 0) := hTpres j hjT
    obtain ⟨g, hg⟩ := hext j
    obtain ⟨M, hM⟩ := hbound j
    have hlog : ∀ T' : ℝ, 0 < T' →
        T'⁻¹ * (Real.log (m.density j (γ 0)) - Real.log M) ≤
          T'⁻¹ * ∫ s in -T'..0, g (γ s) := by
      intro T' hT'
      have hpos : 0 < m.density j (γ (-T')) := (hpat j _).2 hj0
      have hlaw := hΦ.log_density_sub hf hpos hT'.le
      have hend : Φ T'.toNNReal (γ (-T')) = γ 0 := by
        rw [← hγ, Real.coe_toNNReal _ hT'.le, neg_add_cancel]
      rw [hend] at hlaw
      have hint : ∫ s in (0 : ℝ)..T', m.f j (Φ s.toNNReal (γ (-T'))) =
          ∫ s in -T'..0, g (γ s) := by
        have : ∫ s in (0 : ℝ)..T', m.f j (Φ s.toNNReal (γ (-T'))) =
            ∫ s in (0 : ℝ)..T', g (γ (-T' + s)) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le hT'.le] at hs
          have h := hγ (-T') s.toNNReal
          rw [Real.coe_toNNReal _ hs.1] at h
          rw [← h, hg _ (hγΓ _)]
        rw [this, intervalIntegral.integral_comp_add_left (fun s => g (γ s)), add_zero,
          neg_add_cancel]
      rw [← hint, ← hlaw]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hT'.le)
      have := Real.log_le_log hpos (hM (-T'))
      linarith
    have hnonneg : 0 ≤ ∫ x, g x ∂ηα := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hlim : Tendsto (fun T' : ℝ => T'⁻¹ * (Real.log (m.density j (γ 0)) - Real.log M))
          atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.mul_const
          (Real.log (m.density j (γ 0)) - Real.log M)
      have hev : ∀ᶠ T' in atTop, -ε ≤ T'⁻¹ * ∫ s in -T'..0, g (γ s) := by
        filter_upwards [hlim.eventually (lt_mem_nhds (neg_lt_zero.2 hε)),
          eventually_gt_atTop 0] with T' h1 h2
        exact h1.le.trans (hlog T' h2)
      have := (hηαg g).1 (-ε) hev
      linarith
    obtain ⟨ν, hν, hνS, hνΓ, hνA, hνg⟩ :=
      exists_ergodic_of_invariant hAαc hAαΓ (fun p hp => hα p hp) hηα hηαA g
    have hrate : m.growthRate ν j = ∫ x, g x ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hνA] with z hz using (hg z (hAαΓ hz)).symm
    have hpos : 0 < m.growthRate ν j := by
      refine lt_of_le_of_ne (hrate ▸ hnonneg.trans hνg) fun h => ?_
      exact hA3a ν hν hνΓ j (hνS ▸ hjS) h.symm
    change 0 < m.invasionSign Φ j S
    rw [← hνS, invasionSign_eq hA3b hν, sign_pos hpos]
    decide
  · -- species lost cannot invade `T`
    obtain ⟨hiS, hiT⟩ := Finset.mem_sdiff.1 hi
    have hi0 : 0 < m.density i (γ 0) := hSpres i hiS
    obtain ⟨g, hg⟩ := hext i
    obtain ⟨M, hM⟩ := hbound i
    have hlog : ∀ T' : ℝ, 0 < T' →
        T'⁻¹ * ∫ s in (0 : ℝ)..T', g (γ s) ≤
          T'⁻¹ * (Real.log M - Real.log (m.density i (γ 0))) := by
      intro T' hT'
      have hlaw := hΦ.log_density_sub hf hi0 hT'.le
      have hpos : 0 < m.density i (γ T') := (hpat i _).2 hi0
      have hend : Φ T'.toNNReal (γ 0) = γ T' := by
        rw [← hγ, Real.coe_toNNReal _ hT'.le, zero_add]
      rw [hend] at hlaw
      have hint : ∫ s in (0 : ℝ)..T', m.f i (Φ s.toNNReal (γ 0)) =
          ∫ s in (0 : ℝ)..T', g (γ s) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hT'.le] at hs
        have h := hγ 0 s.toNNReal
        rw [Real.coe_toNNReal _ hs.1, zero_add] at h
        rw [← h, hg _ (hγΓ _)]
      rw [← hint, ← hlaw]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hT'.le)
      have := Real.log_le_log hpos (hM T')
      linarith
    have hnonpos : ∫ x, g x ∂ηω ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hlim : Tendsto (fun T' : ℝ => T'⁻¹ * (Real.log M - Real.log (m.density i (γ 0))))
          atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.mul_const
          (Real.log M - Real.log (m.density i (γ 0)))
      have hev : ∀ᶠ T' in atTop, T'⁻¹ * ∫ s in (0 : ℝ)..T', g (γ s) ≤ ε := by
        filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with T' h1 h2
        exact (hlog T' h2).trans h1.le
      have := (hηωg g).2 ε hev
      linarith
    obtain ⟨ν, hν, hνT, hνΓ, hνA, hνg⟩ :=
      exists_ergodic_of_invariant hAωc hAωΓ (fun p hp => hω p hp) hηω hηωA (-g)
    have hrate : m.growthRate ν i = ∫ x, g x ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hνA] with z hz using (hg z (hAωΓ hz)).symm
    have hle : ∫ x, g x ∂ν ≤ ∫ x, g x ∂ηω := by
      have h1 : ∫ x, (-g) x ∂ηω = -∫ x, g x ∂ηω := by
        simp only [FunLike.coe_neg, Pi.neg_apply, integral_neg]
      have h2 : ∫ x, (-g) x ∂ν = -∫ x, g x ∂ν := by
        simp only [FunLike.coe_neg, Pi.neg_apply, integral_neg]
      rw [h1, h2] at hνg
      linarith
    have hneg : m.growthRate ν i < 0 := by
      refine lt_of_le_of_ne (hrate ▸ hle.trans hnonpos) fun h => ?_
      exact hA3a ν hν hνΓ i (hνT ▸ hiT) h
    change m.invasionSign Φ i T < 0
    rw [← hνT, invasionSign_eq hA3b hν, sign_neg hneg]
    decide

end Scheme

end EcologicalModel

end Domains.Biology.Dynamics.InvasionGraph
