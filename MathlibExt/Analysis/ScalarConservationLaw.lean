/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.PoissonDirichlet
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod


/-!
# Integral weak solutions of scalar conservation laws

`MathlibExt.Analysis.ScalarConservationLawWanted.spacetimePoint` places time before space.
`MathlibExt.Analysis.ScalarConservationLawWanted.spacetimeTestDomain` describes test support.
`MathlibExt.Analysis.ScalarConservationLawWanted.IsIntegralWeakSolution` and
`MathlibExt.Analysis.ScalarConservationLawWanted.IsClassicalC1Solution` define the integral and
classical Cauchy problems.

## Main results

* `MathlibExt.Analysis.ScalarConservationLawWanted.classical_C1_solution_is_integral_weak_solution`:
  for `n ≥ 1`, `T > 0`, a `C¹` flux `F`, and initial data `u₀ ∈ L^∞`, every
  `MathlibExt.Analysis.ScalarConservationLawWanted.IsClassicalC1Solution T F u₀ u` is an
  `MathlibExt.Analysis.ScalarConservationLawWanted.IsIntegralWeakSolution T F u₀ u`, so it satisfies
  the integral identity, including its initial-data term.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010,
  Section 3.4.1, pp. 137–139; C. M. Dafermos, *Hyperbolic Conservation Laws in
  Continuum Physics*, 4th ed., Springer, 2016, Section 4.1 (classical Cauchy
  problem), pp. 77–80; Section 4.3 (weak Cauchy problem).
-/

open MeasureTheory Set
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

@[expose] public section

namespace MathlibExt.Analysis.ScalarConservationLawWanted

/-- **Space-time point.** The point of `E (n + 1)` with time coordinate `t` in slot `0`
and space coordinates `x` in slots `1, …, n`: time comes first. -/
noncomputable def spacetimePoint {n : ℕ} (x : E n) (t : ℝ) : E (n + 1) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
    (Fin.cons t ((EuclideanSpace.equiv (Fin n) ℝ) x))

/-- **Space-time test domain.** The set of points of `E (n + 1)` whose time
coordinate (slot `0`) lies strictly below `T`: the set `ℝⁿ × (-∞, T)` with time
first. Test functions supported here are the globally smooth, compactly
supported functions on space-time whose restrictions to `ℝⁿ × [0, T)` form the
test class $C_c^\infty(\mathbb R^n \times [0, T))$; when the time horizon $T$ is positive, they may
be nonzero at time $t = 0$, which is how the integral identity sees the initial data. -/
def spacetimeTestDomain {n : ℕ} (T : ℝ) : Set (E (n + 1)) :=
  {z | z 0 < T}

/-- **Integral weak solution of a scalar conservation law.** Let `T > 0`, let
`F : ℝ → ℝⁿ` be a locally Lipschitz flux function and let `u₀ : ℝⁿ → ℝ` be initial data
with `u₀ ∈ L^∞(ℝⁿ)`. A function `u : ℝⁿ → ℝ → ℝ` with `u ∈ L^∞(ℝⁿ × (0, T))` is
an integral weak solution of the Cauchy problem `∂ₜu + divₓ F(u) = 0` in
`ℝⁿ × (0, T)` with `u(·, 0) = u₀` when, for every test function
`φ ∈ C_c^∞(ℝⁿ × [0, T))`,
`∫₀ᵀ ∫ (u ∂ₜφ + F(u) · ∇ₓφ) dx dt + ∫ u₀ φ(·, 0) dx = 0`.
Space-time is `E (n + 1)` with time first (`spacetimePoint`); test functions are
`IsTestFunctionOn (spacetimeTestDomain T)`, hence possibly nonzero at `t = 0`.
The `LocallyLipschitz F` and `u₀ ∈ L^∞` conditions are standing assumptions on the flux
and the data. Integrals are Lebesgue integrals, taken to be `0`
when the integrand is not integrable.

Sources: L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010,
Section 3.4.1, pp. 137–139; C. M. Dafermos, *Hyperbolic Conservation Laws in
Continuum Physics*, 4th ed., Springer, 2016, Section 4.3 (weak Cauchy problem). -/
def IsIntegralWeakSolution {n : ℕ} (T : ℝ) (F : ℝ → E n) (u₀ : E n → ℝ)
    (u : E n → ℝ → ℝ) : Prop :=
  LocallyLipschitz F ∧
    MemLp u₀ ∞ volume ∧
    MemLp (Function.uncurry u) ∞ (volume.prod (volume.restrict (Ioo 0 T))) ∧
    ∀ φ : E (n + 1) → ℝ, IsTestFunctionOn (spacetimeTestDomain T) φ →
      (∫ t in Ioo 0 T, ∫ x,
        (u x t * partialDeriv 0 φ (spacetimePoint x t) +
          ∑ i, F (u x t) i * partialDeriv i.succ φ (spacetimePoint x t))) +
        ∫ x, u₀ x * φ (spacetimePoint x 0) = 0

/-- **Classical `C¹` solution of a scalar conservation law.** With data as in
`IsIntegralWeakSolution`, `u` is a classical `C¹` solution when it is `C¹` on
the half-open cylinder `ℝⁿ × [0, T)` (up to the initial boundary, with no
regularity imposed at `T`), has differentiable spatial flux components and
satisfies `∂ₜu + divₓ F(u) = 0` at every point of `ℝⁿ × (0, T)`, attains the
initial data `u(·, 0) = u₀`, and lies in `L^∞(ℝⁿ × (0, T))`.

Sources: L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010,
Section 3.4.1, pp. 137–139; C. M. Dafermos, *Hyperbolic Conservation Laws in
Continuum Physics*, 4th ed., Springer, 2016, Section 4.1 (classical Cauchy
problem), pp. 77–80. -/
def IsClassicalC1Solution {n : ℕ} (T : ℝ) (F : ℝ → E n) (u₀ : E n → ℝ)
    (u : E n → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry u) (univ ×ˢ Ico 0 T) ∧
    (∀ (x : E n) (t : ℝ), t ∈ Ioo (0 : ℝ) T →
      (∀ i, DifferentiableAt ℝ (fun y => F (u y t) i) x) ∧
        deriv (fun s => u x s) t + ∑ i, partialDeriv i (fun y => F (u y t) i) x = 0) ∧
    (∀ x, u x 0 = u₀ x) ∧
    MemLp (Function.uncurry u) ∞ (volume.prod (volume.restrict (Ioo 0 T)))

private noncomputable def spacetimeMap {n : ℕ} : E n × ℝ →L[ℝ] E (n + 1) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Fin.cases (ContinuousLinearMap.snd ℝ (E n) ℝ)
      (fun i => (PiLp.proj 2 (fun _ : Fin n => ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (E n) ℝ))))

private theorem spacetimeMap_apply {n : ℕ} (x : E n) (t : ℝ) :
    spacetimeMap (x, t) = spacetimePoint x t := by
  apply (EuclideanSpace.equiv (Fin (n + 1)) ℝ).injective
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [spacetimeMap, spacetimePoint, Fin.cons]

private theorem spacetimeMap_time {n : ℕ} :
    spacetimeMap (0, 1) = (EuclideanSpace.single 0 1 : E (n + 1)) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [spacetimeMap, EuclideanSpace.single]

private theorem spacetimeMap_space {n : ℕ} (i : Fin n) :
    spacetimeMap (EuclideanSpace.single i 1, 0) =
      (EuclideanSpace.single i.succ 1 : E (n + 1)) := by
  ext j
  refine Fin.cases ?_ (fun k => ?_) j <;>
    simp [spacetimeMap, EuclideanSpace.single]

private theorem spacetimeMap_injective {n : ℕ} :
    Function.Injective (spacetimeMap : E n × ℝ → E (n + 1)) := by
  intro p q hpq
  apply Prod.ext
  · ext i
    simpa [spacetimeMap] using congrArg (fun z : E (n + 1) => z i.succ) hpq
  · simpa [spacetimeMap] using congrArg (fun z : E (n + 1) => z 0) hpq

private theorem spacetime_compactSupport {n : ℕ} {φ : E (n + 1) → ℝ}
    (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun p : E n × ℝ => φ (spacetimeMap p)) := by
  exact hφ.comp_isClosedEmbedding
    (spacetimeMap.toLinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.mpr spacetimeMap_injective))

private theorem cylinder_mem_nhds {n : ℕ} {T : ℝ} {p : E n × ℝ}
    (hp : p.2 ∈ Ioo 0 T) : (univ ×ˢ Ico 0 T) ∈ nhds p := by
  apply Filter.mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hp⟩)
  exact prod_mono (Subset.refl _) Ioo_subset_Ico_self

private theorem cylinder_integrable {n : ℕ} {A T : ℝ} (hAT : A < T)
    {g : E n × ℝ → ℝ} (hg : ContinuousOn g (univ ×ˢ Ico 0 T))
    (hgc : HasCompactSupport g) :
    Integrable g (volume.prod (volume.restrict (Ioo 0 A))) := by
  rw [← Measure.restrict_univ (μ := (volume : Measure (E n))), Measure.prod_restrict]
  apply IntegrableOn.of_inter_support
    ((MeasurableSet.univ : MeasurableSet (univ : Set (E n))).prod measurableSet_Ioo)
  have hK : IsCompact (tsupport g ∩ (univ ×ˢ Icc 0 A)) :=
    hgc.inter_right (isClosed_univ.prod isClosed_Icc)
  have hcont : ContinuousOn g (tsupport g ∩ (univ ×ˢ Icc 0 A)) :=
    hg.mono fun p hp => ⟨mem_univ _, hp.2.2.1, hp.2.2.2.trans_lt hAT⟩
  apply (hcont.integrableOn_compact hK).mono_set
  intro p hp
  exact ⟨subset_tsupport g hp.2, mem_univ _, hp.1.2.1.le, hp.1.2.2.le⟩

private theorem within_derivative_compactSupport {n : ℕ} {g : E n × ℝ → ℝ}
    (hgc : HasCompactSupport g) (S : Set (E n × ℝ)) (v : E n × ℝ) :
    HasCompactSupport (fun p => fderivWithin ℝ g S p v) := by
  apply hgc.mono'
  intro p hp
  by_contra hpg
  have heq := (notMem_tsupport_iff_eventuallyEq.mp hpg).fderivWithin_eq_of_nhds
    (𝕜 := ℝ) (s := S)
  exact hp (by simp [heq])

private theorem cylinder_derivative_integrable {n : ℕ} {A T : ℝ} (hAT : A < T)
    {g : E n × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (univ ×ˢ Ico 0 T))
    (hgc : HasCompactSupport g) (v : E n × ℝ) :
    Integrable (fun p => fderivWithin ℝ g (univ ×ˢ Ico 0 T) p v)
      (volume.prod (volume.restrict (Ioo 0 A))) := by
  apply cylinder_integrable hAT
  · exact (hg.continuousOn_fderivWithin
      (uniqueDiffOn_univ.prod (uniqueDiffOn_Ico 0 T)) (by norm_num)).clm_apply continuousOn_const
  · exact within_derivative_compactSupport hgc _ v

private theorem integral_spatial_derivative {n : ℕ} {g : E n → ℝ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (v : E n) :
    (∫ x, fderiv ℝ g x v) = 0 := by
  have hcont : Continuous (fun x => fderiv ℝ g x v) :=
    (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hi : Integrable (fun x => fderiv ℝ g x v) volume :=
    hcont.integrable_of_hasCompactSupport (hgc.fderiv_apply ℝ v)
  have hgi : Integrable g volume := hg.continuous.integrable_of_hasCompactSupport hgc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (by simpa using hi) (by simp) (by simpa using hgi)
    (fun x _ => (hg.differentiable (by norm_num)) x)
    (fun x _ => differentiableAt_const (1 : ℝ)) (v := v)
  have hzero : -(∫ x, fderiv ℝ g x v) = 0 := by simpa using h.symm
  exact neg_eq_zero.mp hzero

private theorem spacetime_test_time_derivative {n : ℕ} {φ : E (n + 1) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (x : E n) (t : ℝ) :
    HasDerivAt (fun s => φ (spacetimePoint x s))
      (partialDeriv 0 φ (spacetimePoint x t)) t := by
  have hp : HasDerivAt (fun s => spacetimeMap (x, s))
      (spacetimeMap (0, 1)) t :=
    spacetimeMap.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  rw [spacetimeMap_time] at hp
  have hd := ((hφ.differentiable (by norm_num)) (spacetimePoint x t)).hasFDerivAt
  have hd' := hd.comp_hasDerivAt t (by simpa only [spacetimeMap_apply] using hp)
  simpa only [Function.comp_def, spacetimeMap_apply, partialDeriv] using hd'

private theorem spacetime_test_spatial_derivative {n : ℕ} {φ : E (n + 1) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (x : E n) (t : ℝ) (i : Fin n) :
    partialDeriv i (fun y => φ (spacetimePoint y t)) x =
      partialDeriv i.succ φ (spacetimePoint x t) := by
  have hp := spacetimeMap.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)
  have hd := ((hφ.differentiable (by norm_num)) (spacetimePoint x t)).hasFDerivAt
  have hd' := hd.comp x (by simpa only [Function.comp_def, spacetimeMap_apply] using hp)
  simp only [Function.comp_def] at hd'
  change (fderiv ℝ (fun y => φ (spacetimePoint y t)) x) (EuclideanSpace.single i 1) = _
  rw [hd'.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    spacetimeMap_space, partialDeriv]

private theorem slice_compactSupport {n : ℕ} {g : E n × ℝ → ℝ}
    (hgc : HasCompactSupport g) (t : ℝ) : HasCompactSupport (fun x => g (x, t)) := by
  have he : Topology.IsClosedEmbedding (ContinuousLinearMap.inl ℝ (E n) ℝ) :=
    (ContinuousLinearMap.inl ℝ (E n) ℝ).toLinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.mpr fun x y h => congrArg Prod.fst h)
  have ht := (Homeomorph.addRight (0, t)).isClosedEmbedding.comp he
  simpa only [Function.comp_def, Homeomorph.coe_addRight, ContinuousLinearMap.inl_apply,
    Prod.mk_add_mk, add_zero, zero_add] using hgc.comp_isClosedEmbedding ht

private theorem slice_contDiff {n : ℕ} {T t : ℝ} (ht : t ∈ Ico 0 T)
    {g : E n × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (univ ×ˢ Ico 0 T)) :
    ContDiff ℝ 1 (fun x => g (x, t)) := by
  apply contDiffOn_univ.mp
  exact hg.comp ((contDiff_id.prodMk contDiff_const).contDiffOn)
    (fun x _ => ⟨mem_univ _, ht⟩)

private theorem slice_derivative {n : ℕ} {T t : ℝ} (ht : t ∈ Ioo 0 T)
    {g : E n × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (univ ×ˢ Ico 0 T)) (x v : E n) :
    fderivWithin ℝ g (univ ×ˢ Ico 0 T) (x, t) (v, 0) =
      fderiv ℝ (fun y => g (y, t)) x v := by
  have hnhds := cylinder_mem_nhds (n := n) (p := (x, t)) ht
  have hd := (hg.differentiableOn (by norm_num) (x, t)
    ⟨mem_univ _, ht.1.le, ht.2⟩).differentiableAt hnhds
  have hd' : HasFDerivAt (fun y => g (y, t))
      (fderiv ℝ g (x, t) ∘L ContinuousLinearMap.inl ℝ (E n) ℝ) x := by
    simpa only [Function.comp_def] using hd.hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
  rw [fderivWithin_of_mem_nhds hnhds, hd'.fderiv]
  rfl

private theorem temporal_derivative {n : ℕ} {T t : ℝ} (ht : t ∈ Ioo 0 T)
    {g : E n × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (univ ×ˢ Ico 0 T)) (x : E n) :
    HasDerivAt (fun s => g (x, s))
      (fderivWithin ℝ g (univ ×ˢ Ico 0 T) (x, t) (0, 1)) t := by
  have hnhds := cylinder_mem_nhds (n := n) (p := (x, t)) ht
  have hd := (hg.differentiableOn (by norm_num) (x, t)
    ⟨mem_univ _, ht.1.le, ht.2⟩).differentiableAt hnhds
  rw [fderivWithin_of_mem_nhds hnhds]
  have hpair : HasDerivAt (fun s : ℝ => (x, s)) (0, 1) t := by
    simpa only [id_eq] using HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t)
  simpa only [Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt t
    hpair

private theorem integral_time_derivative {n : ℕ} {A : ℝ} (hA : 0 ≤ A)
    {w w' : E n → ℝ → ℝ}
    (hw : ∀ x, ContinuousOn (w x) (Icc 0 A))
    (hw' : ∀ x, ContinuousOn (w' x) (Icc 0 A))
    (hd : ∀ x t, t ∈ Ioo 0 A → HasDerivAt (w x) (w' x t) t)
    (hi : Integrable (Function.uncurry w') (volume.prod (volume.restrict (Ioo 0 A)))) :
    (∫ t in Ioo 0 A, ∫ x, w' x t) = ∫ x, w x A - w x 0 := by
  rw [← integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hA]
  have hci : ContinuousOn (w' x) (uIcc 0 A) := by
    simpa only [uIcc_of_le hA] using hw' x
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hA (hw x) (hd x)
    hci.intervalIntegrable

private theorem cylinder_integral_identity {n : ℕ} {A T : ℝ}
    (hA : 0 ≤ A) (hAT : A < T) {g₀ : E n × ℝ → ℝ} {g : Fin n → E n × ℝ → ℝ}
    (hg₀ : ContDiffOn ℝ 1 g₀ (univ ×ˢ Ico 0 T)) (hg₀c : HasCompactSupport g₀)
    (hg : ∀ i, ContDiffOn ℝ 1 (g i) (univ ×ˢ Ico 0 T))
    (hgc : ∀ i, HasCompactSupport (g i)) :
    (∫ t in Ioo 0 A, ∫ x,
      fderivWithin ℝ g₀ (univ ×ˢ Ico 0 T) (x, t) (0, 1) +
      ∑ i, fderivWithin ℝ (g i) (univ ×ˢ Ico 0 T) (x, t)
        (EuclideanSpace.single i 1, 0)) = ∫ x, g₀ (x, A) - g₀ (x, 0) := by
  let d₀ := fun p => fderivWithin ℝ g₀ (univ ×ˢ Ico 0 T) p (0, 1)
  let d := fun i p => fderivWithin ℝ (g i) (univ ×ˢ Ico 0 T) p
    (EuclideanSpace.single i 1, 0)
  have hi₀ := cylinder_derivative_integrable hAT hg₀ hg₀c (0, 1)
  have hi : ∀ i, Integrable (d i) (volume.prod (volume.restrict (Ioo 0 A))) :=
    fun i => cylinder_derivative_integrable hAT (hg i) (hgc i) _
  have ht₀ : (∫ t in Ioo 0 A, ∫ x, d₀ (x, t)) = ∫ x, g₀ (x, A) - g₀ (x, 0) := by
    apply integral_time_derivative hA
    · intro x
      exact hg₀.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨mem_univ _, ht.1, ht.2.trans_lt hAT⟩)
    · intro x
      exact ((hg₀.continuousOn_fderivWithin
        (uniqueDiffOn_univ.prod (uniqueDiffOn_Ico 0 T)) (by norm_num)).clm_apply
          continuousOn_const).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨mem_univ _, ht.1, ht.2.trans_lt hAT⟩)
    · intro x t ht
      exact temporal_derivative ⟨ht.1, ht.2.trans hAT⟩ hg₀ x
    · convert hi₀ using 1
      funext ⟨x, t⟩
      simp only [Function.uncurry_apply_pair, d₀]
  apply Eq.trans ?_ ht₀
  apply integral_congr_ae
  filter_upwards [hi₀.prod_left_ae, ae_all_iff.mpr (fun i => (hi i).prod_left_ae),
    ae_restrict_mem measurableSet_Ioo] with t ht₀i hti ht
  have hz : ∀ i, (∫ x, d i (x, t)) = 0 := by
    intro i
    have heq : (fun x => d i (x, t)) =
        fun x => fderiv ℝ (fun y => g i (y, t)) x (EuclideanSpace.single i 1) := by
      funext x
      exact slice_derivative ⟨ht.1, ht.2.trans hAT⟩ (hg i) x _
    rw [heq]
    exact integral_spatial_derivative (slice_contDiff ⟨ht.1.le, ht.2.trans hAT⟩ (hg i))
      (slice_compactSupport (hgc i) t) _
  rw [integral_add ht₀i (integrable_finsetSum _ (fun i _ => hti i)),
    integral_finsetSum _ (fun i _ => hti i)]
  simp only [hz, Finset.sum_const_zero, add_zero]
  rfl

private theorem classical_integrand_eq {n : ℕ} {T : ℝ} {F : ℝ → E n}
    (hF : ContDiff ℝ 1 F) {u₀ : E n → ℝ} {u : E n → ℝ → ℝ}
    (hu : IsClassicalC1Solution T F u₀ u) {φ : E (n + 1) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (x : E n) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    u x t * partialDeriv 0 φ (spacetimePoint x t) +
        ∑ i, F (u x t) i * partialDeriv i.succ φ (spacetimePoint x t) =
      fderivWithin ℝ (fun p => Function.uncurry u p * φ (spacetimeMap p))
        (univ ×ˢ Ico 0 T) (x, t) (0, 1) +
      ∑ i, fderivWithin ℝ (fun p => F (Function.uncurry u p) i * φ (spacetimeMap p))
        (univ ×ˢ Ico 0 T) (x, t) (EuclideanSpace.single i 1, 0) := by
  let g₀ := fun p => Function.uncurry u p * φ (spacetimeMap p)
  let g := fun i p => F (Function.uncurry u p) i * φ (spacetimeMap p)
  have hφp : ContDiff ℝ 1 (fun p : E n × ℝ => φ (spacetimeMap p)) :=
    hφ.comp spacetimeMap.contDiff
  have hg₀ : ContDiffOn ℝ 1 g₀ (univ ×ˢ Ico 0 T) := hu.1.mul hφp.contDiffOn
  have hg : ∀ i, ContDiffOn ℝ 1 (g i) (univ ×ˢ Ico 0 T) := by
    intro i
    let coord : E n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i
    exact ((coord.contDiff.comp hF).contDiffOn.comp hu.1 (mapsTo_univ _ _)).mul hφp.contDiffOn
  have hφs : ContDiff ℝ 1 (fun y => φ (spacetimePoint y t)) := by
    simpa only [Function.comp_def, spacetimeMap_apply, id_eq] using
      hφp.comp (contDiff_id.prodMk contDiff_const)
  have hut : DifferentiableAt ℝ (fun s => u x s) t := by
    simpa only [Function.uncurry_apply_pair] using (temporal_derivative ht hu.1 x).differentiableAt
  have htime : fderivWithin ℝ g₀ (univ ×ˢ Ico 0 T) (x, t) (0, 1) =
      deriv (fun s => u x s) t * φ (spacetimePoint x t) +
      u x t * partialDeriv 0 φ (spacetimePoint x t) := by
    have hgt : HasDerivAt (fun s => u x s * φ (spacetimePoint x s))
        (fderivWithin ℝ g₀ (univ ×ˢ Ico 0 T) (x, t) (0, 1)) t := by
      simpa only [g₀, Function.uncurry_apply_pair, spacetimeMap_apply] using
        temporal_derivative ht hg₀ x
    exact hgt.unique (hut.hasDerivAt.mul (spacetime_test_time_derivative hφ x t))
  have hspace : ∀ i, fderivWithin ℝ (g i) (univ ×ˢ Ico 0 T) (x, t)
      (EuclideanSpace.single i 1, 0) =
      partialDeriv i (fun y => F (u y t) i) x * φ (spacetimePoint x t) +
      F (u x t) i * partialDeriv i.succ φ (spacetimePoint x t) := by
    intro i
    rw [slice_derivative ht (hg i) x]
    simp only [g, Function.uncurry_apply_pair, spacetimeMap_apply]
    rw [fderiv_fun_mul ((hu.2.1 x t ht).1 i) ((hφs.differentiable (by norm_num)) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    change F (u x t) i * partialDeriv i (fun y => φ (spacetimePoint y t)) x +
      φ (spacetimePoint x t) * partialDeriv i (fun y => F (u y t) i) x = _
    rw [spacetime_test_spatial_derivative hφ]
    ring
  change _ = fderivWithin ℝ g₀ _ _ _ + ∑ i, fderivWithin ℝ (g i) _ _ _
  rw [htime]
  simp_rw [hspace]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hpde := (hu.2.1 x t ht).2
  calc
    _ = (u x t * partialDeriv 0 φ (spacetimePoint x t) +
      ∑ i, F (u x t) i * partialDeriv i.succ φ (spacetimePoint x t)) +
      (deriv (fun s => u x s) t + ∑ i, partialDeriv i (fun y => F (u y t) i) x) *
        φ (spacetimePoint x t) := by rw [hpde, zero_mul, add_zero]
    _ = _ := by ring

/-- **Classical solutions are integral weak solutions.** Let `n ≥ 1`, `T > 0`, let
`F : ℝ → ℝⁿ` be `C¹` and let `u₀ ∈ L^∞(ℝⁿ)`. Every classical `C¹` solution of the
Cauchy problem `∂ₜu + divₓ F(u) = 0`, `u(·, 0) = u₀` is an integral weak solution,
by integration by parts.

Sources: L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010,
Section 3.4.1, pp. 137–139; C. M. Dafermos, *Hyperbolic Conservation Laws in
Continuum Physics*, 4th ed., Springer, 2016, Section 4.1 (classical Cauchy
problem), pp. 77–80; Section 4.3 (weak Cauchy problem). -/
public theorem classical_C1_solution_is_integral_weak_solution {n : ℕ} (hn : 1 ≤ n)
    {T : ℝ} (hT : 0 < T) {F : ℝ → E n} (hF : ContDiff ℝ 1 F)
    {u₀ : E n → ℝ} (hu₀ : MemLp u₀ ∞ volume) {u : E n → ℝ → ℝ}
    (hu : IsClassicalC1Solution T F u₀ u) : IsIntegralWeakSolution T F u₀ u
     := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨hF.locallyLipschitz, hu₀, hu.2.2.2, ?_⟩
  intro φ hφ
  by_cases hφzero : φ = 0
  · subst φ
    simp [partialDeriv]
  have hφ₁ : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_num)
  have hne : (tsupport φ).Nonempty := by
    by_contra hne
    apply hφzero
    funext z
    exact image_eq_zero_of_notMem_tsupport (fun hz => hne ⟨z, hz⟩)
  let timeCoord : E ((1 + m) + 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin ((1 + m) + 1) => ℝ) 0
  obtain ⟨z, hz, hmax⟩ := hφ.2.1.exists_isMaxOn hne timeCoord.continuous.continuousOn
  have hzT : z 0 < T := hφ.2.2 hz
  have hupper : ∀ w ∈ tsupport φ, w 0 ≤ z 0 := fun w hw => hmax hw
  obtain ⟨A, hA, hzA, hAT⟩ : ∃ A : ℝ, 0 < A ∧ z 0 < A ∧ A < T := by
    have hm : max 0 (z 0) < T := max_lt hT hzT
    refine ⟨(max 0 (z 0) + T) / 2, ?_, ?_, ?_⟩ <;>
      linarith [le_max_left 0 (z 0), le_max_right 0 (z 0)]
  have hvanish (x : E (1 + m)) {t : ℝ} (ht : A ≤ t) :
      φ (spacetimePoint x t) = 0 ∧ ∀ i, partialDeriv i φ (spacetimePoint x t) = 0 := by
    have hnot : spacetimePoint x t ∉ tsupport φ := by
      intro hp
      have hle : t ≤ z 0 := by
        simpa [spacetimePoint] using hupper (spacetimePoint x t) hp
      linarith
    refine ⟨image_eq_zero_of_notMem_tsupport hnot, fun i => ?_⟩
    rw [partialDeriv, fderiv_of_notMem_tsupport ℝ hnot]
    simp
  let g₀ := fun p => Function.uncurry u p * φ (spacetimeMap p)
  let g := fun i p => F (Function.uncurry u p) i * φ (spacetimeMap p)
  let integrand := fun x t => u x t * partialDeriv 0 φ (spacetimePoint x t) +
    ∑ i, F (u x t) i * partialDeriv i.succ φ (spacetimePoint x t)
  have hφp : ContDiff ℝ 1 (fun p : E (1 + m) × ℝ => φ (spacetimeMap p)) :=
    hφ₁.comp spacetimeMap.contDiff
  have hg₀ : ContDiffOn ℝ 1 g₀ (univ ×ˢ Ico 0 T) := hu.1.mul hφp.contDiffOn
  have hg : ∀ i, ContDiffOn ℝ 1 (g i) (univ ×ˢ Ico 0 T) := by
    intro i
    let coord : E (1 + m) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (1 + m) => ℝ) i
    exact ((coord.contDiff.comp hF).contDiffOn.comp hu.1 (mapsTo_univ _ _)).mul hφp.contDiffOn
  have hφpc := spacetime_compactSupport hφ.2.1
  have hg₀c : HasCompactSupport g₀ := hφpc.mul_left
  have hgc : ∀ i, HasCompactSupport (g i) := fun i => hφpc.mul_left
  have hid : (∫ t in Ioo 0 A, ∫ x, integrand x t) = ∫ x, g₀ (x, A) - g₀ (x, 0) := by
    calc
      _ = ∫ t in Ioo 0 A, ∫ x,
          fderivWithin ℝ g₀ (univ ×ˢ Ico 0 T) (x, t) (0, 1) +
          ∑ i, fderivWithin ℝ (g i) (univ ×ˢ Ico 0 T) (x, t)
            (EuclideanSpace.single i 1, 0) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        apply integral_congr_ae
        filter_upwards [] with x
        exact classical_integrand_eq hF hu hφ₁ x ⟨ht.1, ht.2.trans hAT⟩
      _ = _ := cylinder_integral_identity hA.le hAT hg₀ hg₀c hg hgc
  have houter (t : ℝ) (ht : A ≤ t) : (∫ x, integrand x t) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [] with x
    simp only [integrand, (hvanish x ht).2, mul_zero, Finset.sum_const_zero, add_zero,
      Pi.zero_apply]
  have hext : (∫ t in Ioo 0 T, ∫ x, integrand x t) = ∫ t in Ioo 0 A, ∫ x, integrand x t := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (s := Ioo 0 A) (t := Ioo 0 T)
      measurableSet_Ioo.nullMeasurableSet
      (fun t ht => ⟨ht.1, ht.2.trans hAT⟩)
    filter_upwards [] with t ht
    exact houter t (le_of_not_gt fun h => ht.2 ⟨ht.1.1, h⟩)
  have hinit (x : E (1 + m)) : g₀ (x, 0) = u₀ x * φ (spacetimePoint x 0) := by
    simp only [g₀, Function.uncurry_apply_pair, spacetimeMap_apply, hu.2.2.1 x]
  have hend (x : E (1 + m)) : g₀ (x, A) = 0 := by
    simp only [g₀, spacetimeMap_apply, (hvanish x (le_refl A)).1, mul_zero]
  change (∫ t in Ioo 0 T, ∫ x, integrand x t) + ∫ x, u₀ x * φ (spacetimePoint x 0) = 0
  rw [hext, hid]
  simp only [hend, hinit, zero_sub, integral_neg, neg_add_cancel]

end MathlibExt.Analysis.ScalarConservationLawWanted
