/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Kernel.MarkedPassage
public import MathlibExt.Analysis.Integration.VolterraFirstKind
public import MathlibExt.Probability.Distributions.GaussianErf
public import Mathlib.Probability.Process.HittingTime
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# First passage of one coordinate of a bivariate diffusion

The restart law is the strong Markov input; the decomposition over the time and the unobserved
coordinate is proved by disintegration. No density or nondegeneracy of the second coordinate is
needed. A diagonal trace, not the instantaneous transition at the barrier, enters the derivative.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Real

namespace BivariateFirstPassage

/-- **First passage of the first coordinate.**
Let `X` be a real-time planar process and `S` a real threshold.
Take the infimum of the nonnegative times at which the first coordinate is at least `S`.
Use `-1` if this set is empty, so that no path that never hits contributes to a window `[0,t]`.

Sources: Benedetto, Sacerdote and Zucca, [arXiv:1204.5307v2](https://arxiv.org/abs/1204.5307),
§2, definition preceding equation (2); `-1` represents infinite passage time. -/
noncomputable def passageTime {Ω : Type*} (X : ℝ → Ω → ℝ × ℝ) (S : ℝ) (ω : Ω) : ℝ :=
  (hittingAfter (fun t w => (X t w).1) (Ici S) 0 ω).untopD (-1)

/-- **Passage data for a planar process started at the origin.**
Let `μ` be a probability measure on the sample space of a real-time planar process `X`.
Assume `S>0`.
Assume `X(0)=0` almost surely.
Assume the endpoints `X(t)` are measurable for `t≥0`.
Assume the passage time `T` (with `-1` for no hit) and the mark `Z=X₂(T)` are measurable.
Assume the time law has measurable nonnegative density `g` on each `[0,t]`, `t≥0`; its finite
part need not have mass one.
Assume the time-state transition kernels `Pₜ(s,x)` are probability kernels and give the
conditional endpoint law given `X(s)=x` for every deterministic `0≤s≤t`.
For every `t≥0`, assume `Pₜ(s,(S,z))` is the conditional law of `X(t)` given `(T,Z)=(s,z)`,
almost everywhere on `0≤s≤t` for the joint time-mark law. This is the stopped strong Markov
property used here.

Sources: Benedetto, Sacerdote and Zucca, [arXiv:1204.5307v2](https://arxiv.org/abs/1204.5307),
§§2–3, equations (2)–(4), (7) and (16). -/
structure PassageLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℝ → Ω → ℝ × ℝ) (S : ℝ) where
  positive : 0 < S
  origin : ∀ᵐ ω ∂μ, X 0 ω = 0
  endpoint : ∀ t, 0 ≤ t → Measurable (X t)
  timeMeas : Measurable (passageTime X S)
  markMeas : Measurable (fun ω => (X (passageTime X S ω) ω).2)
  density : ℝ → ℝ≥0
  densityMeas : Measurable density
  timeLaw : ∀ t, 0 ≤ t → (μ.map (passageTime X S)).restrict (Icc 0 t) =
    (volume.restrict (Icc 0 t)).withDensity fun s => (density s : ℝ≥0∞)
  transition : ℝ → Kernel (ℝ × (ℝ × ℝ)) (ℝ × ℝ)
  markov : ∀ t, IsMarkovKernel (transition t)
  deterministic : ∀ s t, 0 ≤ s → s ≤ t →
    condDistrib (X t) (X s) μ =ᵐ[μ.map (X s)] fun x => transition t (s, x)
  stopped : ∀ t, 0 ≤ t →
    condDistrib (X t) (fun ω => (passageTime X S ω, (X (passageTime X S ω) ω).2)) μ
      =ᵐ[(μ.map fun ω => (passageTime X S ω, (X (passageTime X S ω) ω).2)).restrict
        (Icc 0 t ×ˢ univ)] fun p => transition t (p.1, S, p.2)

namespace PassageLaw

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → ℝ × ℝ} {S : ℝ}

/-- **Boundary tail averaged over the hidden coordinate.**
Let `L` be passage data at threshold `S` and let `s,t` be real times.
`averagedTail (s,t)` is the expectation, under the conditional law of `X₂(T)` given `T=s`,
of the probability that the first coordinate of the process restarted from `(S,z)` at `s` is
at least `S` at time `t`. The restart specification determines this only almost everywhere on
`0 ≤ s ≤ t`; no continuity or choice of diagonal trace is asserted.

Sources: Benedetto, Sacerdote and Zucca, [arXiv:1204.5307v2](https://arxiv.org/abs/1204.5307),
Theorem 2, kernel following equation (18). -/
noncomputable def averagedTail (L : PassageLaw μ X S) (p : ℝ × ℝ) : ℝ :=
  ∫ z, (L.transition p.2 (p.1, S, z)).real (Prod.fst ⁻¹' Ici S)
    ∂condDistrib (fun ω => (X (passageTime X S ω) ω).2) (passageTime X S) μ p.1

omit [MeasurableSpace Ω] in
private theorem reached {t : ℝ} (ht : 0 ≤ t) {ω : Ω} (hx : S ≤ (X t ω).1) :
    passageTime X S ω ∈ Icc 0 t := by
  classical
  let a := {s : ℝ | 0 ≤ s ∧ S ≤ (X s ω).1}
  have ha : a.Nonempty := ⟨t, ht, hx⟩
  have hb : BddBelow a := ⟨0, fun _ hs => hs.1⟩
  have he : passageTime X S ω = sInf a := by
    have hex : ∃ j : ℝ, 0 ≤ j ∧ (X j ω).1 ∈ Ici S := ⟨t, ht, hx⟩
    change (if ∃ j : ℝ, 0 ≤ j ∧ (X j ω).1 ∈ Ici S then ↑(sInf a : ℝ)
      else (⊤ : WithTop ℝ)).untopD (-1) = _
    rw [ite_eq_left hex, WithTop.untopD_coe]
  rw [he]
  exact ⟨le_csInf ha (fun _ hs => hs.1), csInf_le hb ⟨ht, hx⟩⟩

/-- **Renewal measure on the far side of the boundary.**
Assume passage data `L` with density `g` and its stopped strong Markov kernel.
Assume `t ≥ 0`.
Assume `A` is measurable and every `(x₁,x₂)` in `A` satisfies `x₁ ≥ S`.
Then the endpoint probability of `A` is the integral over `0 ≤ s ≤ t` of `g(s)` times
its restart probability averaged over the conditional law of the mark given `T=s`.
Strict upper rectangles give the bivariate tail identity; no joint density is needed.

Sources: Benedetto, Sacerdote and Zucca, [arXiv:1204.5307v2](https://arxiv.org/abs/1204.5307),
Theorem 1, equations (5) and (7), and the mark disintegration (18). The measurable-set
formulation is derived here. -/
theorem renewalMeasure (L : PassageLaw μ X S) {t : ℝ} (ht : 0 ≤ t) {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) (beyond : A ⊆ Prod.fst ⁻¹' Ici S) :
    μ.real (X t ⁻¹' A) = ∫ s in (0 : ℝ)..t, (L.density s : ℝ) *
      ∫ z, (L.transition t (s, S, z)).real A
        ∂condDistrib (fun ω => (X (passageTime X S ω) ω).2) (passageTime X S) μ s := by
  let Z ω := (X (passageTime X S ω) ω).2
  let η := condDistrib Z (passageTime X S) μ
  let := L.markov t
  let κ := (L.transition t).comap (fun p : ℝ × ℝ => (p.1, S, p.2))
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  let f (s : ℝ) := ∫⁻ z, κ (s, z) A ∂η s
  have hf : Measurable f := (Kernel.measurable_coe κ hA).lintegral_kernel_prod_right'
  have hf' (s : ℝ) : f s < ∞ := by
    have hle : f s ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂η s :=
      lintegral_mono fun z => prob_le_one
    simpa using hle.trans_lt (by simp)
  have hr (s : ℝ) : (f s).toReal = ∫ z, (L.transition t (s, S, z)).real A ∂η s := by
    symm
    apply integral_toReal
    · exact ((Kernel.measurable_coe κ hA).comp (measurable_const.prodMk measurable_id)).aemeasurable
    · exact .of_forall fun _ => measure_lt_top _ _
  have he := measure_preimage_eq_setLIntegral_marked (κ := κ) L.timeMeas L.markMeas
    (L.endpoint t ht).aemeasurable measurableSet_Icc hA
    (fun _ hx => reached ht (beyond hx)) (L.stopped t ht)
  change μ (X t ⁻¹' A) = ∫⁻ s in Icc 0 t, f s ∂μ.map (passageTime X S) at he
  rw [L.timeLaw t ht,
    lintegral_withDensity_eq_lintegral_mul _ L.densityMeas.coe_nnreal_ennreal hf] at he
  rw [Measure.real, he, ← integral_toReal ((L.densityMeas.coe_nnreal_ennreal.mul hf).aemeasurable)
    (.of_forall fun s => ENNReal.mul_lt_top ENNReal.coe_lt_top (hf' s)),
    intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
  exact integral_congr_ae (.of_forall fun s => by simp [Pi.mul_apply, ENNReal.toReal_mul, hr, η, Z])

/-- **First-kind boundary renewal equation.**
Assume passage data `L` for a planar process at threshold `S`.
Assume `t ≥ 0`.
The probability that `X₁(t) ≥ S` is the integral from zero to `t` of the density times the tail
averaged against the conditional mark law. This uses the density and the strong Markov restart
law in `L`, but does not need continuity of that tail or its derivative.

Sources: Benedetto, Sacerdote and Zucca, [arXiv:1204.5307v2](https://arxiv.org/abs/1204.5307),
Theorem 2, equation (16), using Theorem 1 and the disintegration in equation (18). -/
theorem firstKind (L : PassageLaw μ X S) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | S ≤ (X t ω).1} = ∫ s in (0 : ℝ)..t, (L.density s : ℝ) * L.averagedTail (s, t) :=
  L.renewalMeasure ht (measurable_fst measurableSet_Ici) Subset.rfl

private theorem regular_eq (L : PassageLaw μ X S) {K : ℝ × ℝ → ℝ}
    (agree : ∀ s t, 0 < s → s < t → K (s, t) = L.averagedTail (s, t)) (t : ℝ) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, (L.density s : ℝ) * K (s, t)) = μ.real {ω | S ≤ (X t ω).1} := by
  rw [L.firstKind ht]
  exact intervalIntegral.integral_congr_Ioo_of_le ht fun s hs =>
    congrArg (_ * ·) (agree s t hs.1 hs.2)

/-- **Second-kind equation for the passage density.**
Assume passage data `L` with density `g` continuous on `[0,∞)`.
Assume `K,D` form a regular Volterra kernel and its time derivative.
Assume `K` agrees with the averaged tail on `0<s<t`.
Fix `t≥0` with `K(t,t) ≠ 0`.
The density equals the right derivative of the crossing probability minus `∫₀ᵗ g(s)D(s,t) ds`,
divided by `K(t,t)`. This is the diagonal trace of `K`, not a prescribed instantaneous probability.

Sources: Benedetto, Sacerdote and Zucca, [arXiv:1204.5307v2](https://arxiv.org/abs/1204.5307),
Theorem 2, equation (16); the second-kind equation is derived here by right differentiation. -/
theorem secondKind (L : PassageLaw μ X S) {K D : ℝ × ℝ → ℝ} (reg : Volterra.RegularKernel K D)
    (hg : ContinuousOn (fun s => (L.density s : ℝ)) (Ici 0))
    (agree : ∀ s t, 0 < s → s < t → K (s, t) = L.averagedTail (s, t))
    {t : ℝ} (ht : 0 ≤ t) (hdiag : K (t, t) ≠ 0) :
    (L.density t : ℝ) = (derivWithin (fun u => μ.real {ω | S ≤ (X u ω).1}) (Icc t (t + 1)) t -
      ∫ s in (0 : ℝ)..t, (L.density s : ℝ) * D (s, t)) / K (t, t) := by
  have h := (reg.hasDerivWithinAt_integral hg ht).congr_of_mem
    (fun u hu => (L.regular_eq agree u (ht.trans hu.1)).symm) (left_mem_Icc.mpr (by linarith))
  rw [h.derivWithin (uniqueDiffOn_Icc (show t < t + 1 by linarith) t ⟨le_rfl, by linarith⟩)]
  exact (eq_div_iff hdiag).2 (by ring)

/-- **Uniqueness given a regular representative of the averaged boundary tail.**
Assume passage data `L` with passage density continuous on `[0,∞)`.
Assume `K(s,t)` and `D(s,t)` are continuous on `0 ≤ s ≤ t`.
Assume that for every `s ≥ 0`, `K(s,·)` has derivative `D(s,t)` relative to `[s,∞)` at each `t ≥ s`.
Assume `K(s,t) = L.averagedTail (s,t)` **pointwise** for every `0 < s < t`.
Assume the continuous diagonal trace `K(t,t)` is nonzero for every `t ≥ 0`.
Let `v` be continuous on `[0,∞)` and satisfy the first-kind equation there with kernel `K`.
Then `v` equals the passage density throughout `[0,∞)`.

The conditional mark law is determined only almost everywhere for the passage-time law.
Pointwise agreement concerns the chosen version; neither this agreement nor a regular
representative with nonzero diagonal is inferred from disintegration. The diagonal trace is
not a value prescribed by the zero-lag transition law.

Sources: Benedetto, Sacerdote and Zucca, [arXiv:1204.5307v2](https://arxiv.org/abs/1204.5307),
Theorem 2, uniqueness following (16); here the averaged-kernel regularity is an explicit input. -/
theorem uniqueFirstKind (L : PassageLaw μ X S) {K D : ℝ × ℝ → ℝ} (reg : Volterra.RegularKernel K D)
    (diag : ∀ t, 0 ≤ t → K (t, t) ≠ 0) (hg : ContinuousOn (fun s => (L.density s : ℝ)) (Ici 0))
    (agree : ∀ s t, 0 < s → s < t → K (s, t) = L.averagedTail (s, t))
    {v : ℝ → ℝ} (hv : ContinuousOn v (Ici 0))
    (sol : ∀ t, 0 ≤ t → μ.real {ω | S ≤ (X t ω).1} = ∫ s in (0 : ℝ)..t, v s * K (s, t)) :
    EqOn v (fun s => (L.density s : ℝ)) (Ici 0) :=
  reg.eqOn_of_integral_eq diag hv hg fun t ht =>
    (sol t ht).symm.trans (L.regular_eq agree t ht).symm

private theorem fromOrigin (L : PassageLaw μ X S) {t : ℝ} (ht : 0 ≤ t) :
    μ.map (X t) = L.transition t (0, 0) := by
  have h₀ : μ.map (X 0) = Measure.dirac 0 := by
    calc
      _ = μ.map (fun _ => (0 : ℝ × ℝ)) := Measure.map_congr L.origin
      _ = _ := by simp [Measure.map_const]
  have hc := L.deterministic 0 t le_rfl ht
  rw [h₀, Filter.EventuallyEq, ae_dirac_eq] at hc
  have h := condDistrib_comp_map (μ := μ) (L.endpoint 0 le_rfl).aemeasurable
    (L.endpoint t ht).aemeasurable
  change (μ.map (X 0)).bind (condDistrib (X t) (X 0) μ) = μ.map (X t) at h
  rw [h₀, Measure.dirac_bind (Kernel.measurable _) _] at h
  exact h.symm.trans hc

private theorem twice_tail {E : Type*} [MeasurableSpace E] (ν : Measure E) {Y : E → ℝ}
    (hY : Measurable Y) {m S : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (h : ν.map Y = gaussianReal m v) :
    2 * ν.real (Y ⁻¹' Ici S) = 1 - erf ((S - m) / √(2 * (v : ℝ))) := by
  rw [← map_measureReal_apply hY measurableSet_Ici, h]
  have htail := gaussianReal_real_Ici_eq_erf m (m - S) hv
  rw [show m - (m - S) = S by ring, show m - S = -(S - m) by ring, neg_div, erf_neg] at htail
  linarith

/-- **Gaussian first-kind equation.**
Fix `t>0` and passage data `L`.
Suppose the transition from the origin at zero to time `t` has first marginal Gaussian with
mean `m₀` and positive variance `v₀`.
For every `0<s<t` and mark `z`, suppose the first restart marginal has Gaussian law with
mean `m(s,z)` and positive variance `v(s,z)`.
Then twice the initial upper tail `1-erf((S-m₀)/√(2v₀))` equals
the passage-density integral of the conditional expectation of `1-erf((S-m(s,z))/√(2v(s,z)))`.
No nonzero variance is required at `s=t`.

To specialize to the planar SDE (8), `m₀` and `v₀` must be the first entry of the mean (11)
and the `(1,1)` entry of the covariance (12) for the transition from `(0,0)` at time zero.
The restart parameters `m(s,z)` and `v(s,z)` must be the same entries for the transition from
`(S,z)` at time `s`. The Gaussian transition laws with these parameters are inputs here:
this theorem does not construct the SDE solution or derive its mean and covariance.

Sources: Benedetto, Sacerdote and Zucca, [arXiv:1204.5307v2](https://arxiv.org/abs/1204.5307),
Corollary 3, equation (19); equations (8), (11) and (12) identify the source's SDE application. -/
theorem gaussianFirstKind (L : PassageLaw μ X S) {t : ℝ} (ht : 0 < t) {m₀ : ℝ} {v₀ : ℝ≥0}
    (hv₀ : v₀ ≠ 0) (initial : (L.transition t (0, 0)).map Prod.fst = gaussianReal m₀ v₀)
    {m : ℝ → ℝ → ℝ} {v : ℝ → ℝ → ℝ≥0}
    (hv : ∀ s ∈ Ioo 0 t, ∀ z, v s z ≠ 0)
    (gauss : ∀ s ∈ Ioo 0 t, ∀ z,
      (L.transition t (s, S, z)).map Prod.fst = gaussianReal (m s z) (v s z)) :
    1 - erf ((S - m₀) / √(2 * (v₀ : ℝ))) = ∫ s in (0 : ℝ)..t, (L.density s : ℝ) *
      ∫ z, 1 - erf ((S - m s z) / √(2 * (v s z : ℝ)))
        ∂condDistrib (fun ω => (X (passageTime X S ω) ω).2) (passageTime X S) μ s := by
  have hm : μ.map (fun ω => (X t ω).1) = gaussianReal m₀ v₀ := by
    rw [← L.fromOrigin ht.le, Measure.map_map measurable_fst (L.endpoint t ht.le)] at initial
    exact initial
  rw [← twice_tail μ ((L.endpoint t ht.le).fst) hv₀ hm (S := S)]
  change 2 * μ.real {ω | S ≤ (X t ω).1} = _
  rw [L.firstKind ht.le, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le ht.le
  intro s hs
  dsimp only
  rw [mul_left_comm, averagedTail, ← integral_const_mul]
  exact congrArg (_ * ·) (integral_congr_ae (.of_forall fun z =>
    twice_tail _ measurable_fst (hv s hs z) (gauss s hs z)))

end PassageLaw
end BivariateFirstPassage
