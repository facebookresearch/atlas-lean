/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Order.Filter.Extr
public import MathlibExt.Analysis.PDE.NeumannCylinder
public import MathlibExt.Analysis.PDE.HeatMaximumPrinciple

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Maximum principles for second-order uniformly parabolic operators

Let `U` be a nonempty bounded open subset of `ℝⁿ` and `T > 0`. The space-time cylinder is
`U_T = (0, T] × U`, with time as the first coordinate, closure `[0, T] × closure U`, and
parabolic boundary `parabolicBoundary U T`. Let
`Lu = -∑ᵢⱼ aⁱʲ u_{xᵢxⱼ} + ∑ᵢ bⁱ u_{xᵢ} + c u` be uniformly elliptic with symmetric
coefficients `aⁱʲ = aʲⁱ` and continuous bounded coefficients on `U_T`. A classical
subsolution `u ∈ C^{2,1}(U_T) ∩ C(closure U_T)` of `u_t + Lu ≤ 0` cannot exceed the maximum
of its positive part on the parabolic boundary: if `c ≡ 0` the maximum over the closed
cylinder is attained on the parabolic boundary, and if `c ≥ 0` it is bounded by the maximum
of `u⁺ = max(u, 0)` there.

## Main results

* `weak_maximum_principle`: weak maximum principle for `c ≡ 0` and for `c ≥ 0`.
* `strong_maximum_principle`: an attained maximum propagates to all earlier positive times
  on a connected spatial domain, with the same alternatives on the reaction term and
  a nonnegative maximum in the `c ≥ 0` case.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, Section 7.1.4,
  Theorems 8 and 9 (Weak maximum principle for parabolic equations), pp. 390–392,
  https://doi.org/10.1090/gsm/019.
-/

@[expose] public section

open Set Filter Topology

open MathlibExt.Analysis.PDE.HeatMaximumPrinciple
open MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple

namespace MathlibExt.Analysis.UniformlyParabolicMaximumPrinciple

private theorem left_derivative_nonneg {g : ℝ → ℝ} {d t : ℝ}
    (ht : 0 < t) (hd : HasDerivWithinAt g d (Iic t) t)
    (hmax : ∀ s ∈ Icc 0 t, g s ≤ g t) : 0 ≤ d := by
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hd.Iio_of_Iic
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds ht)]
    with s hs hs0
  simp only [slope, smul_eq_mul, vsub_eq_sub]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr hs.le))
    (sub_nonpos.mpr (hmax s ⟨hs0.le, hs.le⟩))

private lemma posSemidef_of_elliptic {n : ℕ} {a : Matrix (Fin n) (Fin n) ℝ}
    (ha : a.IsSymm) {θ : ℝ} (hθ : 0 ≤ θ)
    (hell : ∀ ξ : EuclideanSpace ℝ (Fin n), θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a i j * ξ i * ξ j) :
    a.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr ha) ?_
  intro ξ
  have hq := (mul_nonneg hθ (sq_nonneg ‖WithLp.toLp 2 ξ‖)).trans (hell (WithLp.toLp 2 ξ))
  convert hq using 1
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem weighted_hessian_nonpos {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hmax : IsLocalMax f x)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    (∑ i, ∑ j, A i j *
      iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) ≤ 0 := by
  classical
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  have hsum (w : EuclideanSpace ℝ (Fin n)) :
      ∑ i, w i • EuclideanSpace.single i 1 = w := by
    simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w
  have hquad (w : EuclideanSpace ℝ (Fin n)) :
      (∑ i, ∑ j, w i * w j *
        iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) =
      iteratedFDeriv ℝ 2 f x ![w, w] := by
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      _ = (fderiv ℝ (fderiv ℝ f) x)
          (∑ i, w i • EuclideanSpace.single i 1)
          (∑ j, w j • EuclideanSpace.single j 1) := by
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
          Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by rw [hsum]
  have heq : (∑ i, ∑ j, A i j *
      iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) =
      ∑ k, iteratedFDeriv ℝ 2 f x ![WithLp.toLp 2 (v k), WithLp.toLp 2 (v k)] := by
    rw [hv]
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, star_trivial, Finset.sum_mul]
    calc
      _ = ∑ i, ∑ k, ∑ j, v k i * v k j *
          iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
      _ = ∑ k, ∑ i, ∑ j, v k i * v k j *
          iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k hk
        exact hquad (WithLp.toLp 2 (v k))
  rw [heq]
  exact Finset.sum_nonpos fun k _ =>
    iteratedFDeriv_two_nonpos_of_isLocalMax hf hmax (WithLp.toLp 2 (v k))

private theorem boundary_bound {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {T m : ℝ}
    (hT : 0 < T) (hUb : Bornology.IsBounded U) (hU : IsOpen U)
    {u ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2)
      (Icc 0 T ×ˢ closure U))
    (ht : ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
      HasDerivWithinAt (fun s => u s x) (ut t x) (Iic t) t)
    (hboundary : ∀ p ∈ MathlibExt.Analysis.PDE.HeatMaximumPrinciple.parabolicBoundary U T,
      u p.1 p.2 ≤ m)
    (hcritical : ∀ t ∈ Ioc 0 T, ∀ x ∈ U, m < u t x → IsLocalMax (u t) x → ut t x ≤ 0) :
    ∀ p ∈ Icc 0 T ×ˢ closure U, u p.1 p.2 ≤ m := by
  intro p hp
  by_contra hle
  have hgap : 0 < u p.1 p.2 - m := sub_pos.mpr (lt_of_not_ge hle)
  let ε := (u p.1 p.2 - m) / (2 * (T + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεT : ε * T < u p.1 p.2 - m := by
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  let v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q => u q.1 q.2 - ε * q.1
  have hvp : m < v p := by
    dsimp [v]
    nlinarith [mul_le_mul_of_nonneg_left hp.1.2 hε.le]
  obtain ⟨q, hq, hqmax⟩ := (isCompact_Icc.prod hUb.isCompact_closure).exists_isMaxOn
    ⟨p, hp⟩ (hc.sub (continuousOn_const.mul continuous_fst.continuousOn) :
      ContinuousOn v (Icc 0 T ×ˢ closure U))
  have hvq : m < v q := hvp.trans_le (hqmax hp)
  have huq : m < u q.1 q.2 := by
    dsimp [v] at hvq
    nlinarith [mul_nonneg hε.le hq.1.1]
  have hqΓ : q ∉ parabolicBoundary U T := by
    intro hqΓ
    have := hboundary q hqΓ
    dsimp [v] at hvq
    nlinarith [mul_nonneg hε.le hq.1.1]
  have hq0 : 0 < q.1 := by
    rcases hq.1.1.lt_or_eq with h | h
    · exact h
    · exact (hqΓ (Or.inl ⟨h.symm, hq.2⟩)).elim
  have hqx : q.2 ∈ U := by
    by_contra hnot
    apply hqΓ
    refine Or.inr ⟨hq.1, ?_⟩
    rw [frontier, hU.interior_eq]
    exact ⟨hq.2, hnot⟩
  have hqt : q.1 ∈ Ioc 0 T := ⟨hq0, hq.1.2⟩
  have hspace : IsLocalMax (u q.1) q.2 := by
    filter_upwards [hU.mem_nhds hqx] with y hy
    have h := hqmax (show (q.1, y) ∈ Icc 0 T ×ˢ closure U from ⟨hq.1, subset_closure hy⟩)
    change u q.1 y - ε * q.1 ≤ u q.1 q.2 - ε * q.1 at h
    exact (sub_le_sub_iff_right _).mp h
  have htime : ∀ s ∈ Icc 0 q.1, u s q.2 - ε * s ≤ u q.1 q.2 - ε * q.1 := by
    intro s hs
    exact hqmax (show (s, q.2) ∈ Icc 0 T ×ˢ closure U from
      ⟨⟨hs.1, hs.2.trans hq.1.2⟩, hq.2⟩)
  have hder : HasDerivWithinAt (fun s => u s q.2 - ε * s)
      (ut q.1 q.2 - ε) (Iic q.1) q.1 := by
    exact (ht q.1 hqt q.2 hqx).sub
      (((hasDerivAt_id q.1).const_mul ε).hasDerivWithinAt.congr_deriv (by simp))
  have hnonneg := left_derivative_nonneg hq0 hder htime
  have hnonpos := hcritical q.1 hqt q.2 hqx huq hspace
  linarith

/-- **Weak maximum principle for second-order uniformly parabolic operators.** Let `U` be a
nonempty bounded open subset of `ℝⁿ` (`EuclideanSpace ℝ (Fin n)`) and `T > 0` (nonemptiness
is the standard domain hypothesis). Let `Lu = -∑ᵢⱼ aⁱʲ u_{xᵢxⱼ} + ∑ᵢ bⁱ u_{xᵢ} + c u` with
symmetric uniformly elliptic `a` and continuous bounded coefficients on
`U_T = (0, T] × U`, and let `u ∈ C^{2,1}(U_T) ∩ C(closure U_T)` satisfy `u_t + Lu ≤ 0` on
`U_T`, with `ut` its left time derivative. If `c ≡ 0` on `U_T`, `u` attains its maximum over
`[0, T] × closure U` on the parabolic boundary; if `c ≥ 0` on `U_T`, every value of `u` on
the closed cylinder is bounded by `max (u q) 0` for some parabolic-boundary point `q`, i.e.
`max u ≤ max u⁺` on the parabolic boundary. This is Section 7.1.4, Theorems 8 and 9, of
L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, pp. 390–392,
https://doi.org/10.1090/gsm/019. -/
public theorem weak_maximum_principle {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hT : 0 < T)
    (hUb : Bornology.IsBounded U) (hU : IsOpen U) (hne : U.Nonempty)
    {u ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2)
      (Icc 0 T ×ˢ closure U))
    (hx : ∀ t ∈ Ioc 0 T, ∀ x ∈ U, ContDiffAt ℝ 2 (u t) x)
    (ht : ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
      HasDerivWithinAt (fun s => u s x) (ut t x) (Iic t) t)
    (hsymm : ∀ t ∈ Ioc 0 T, ∀ x ∈ U, (a t x).IsSymm)
    (hell : ∃ θ > 0, ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a t x i j * ξ i * ξ j)
    (ha_cont : ∀ i j, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => a p.1 p.2 i j) (Ioc 0 T ×ˢ U))
    (hb_cont : ∀ i, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => b p.1 p.2 i) (Ioc 0 T ×ˢ U))
    (hc_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => c p.1 p.2) (Ioc 0 T ×ˢ U))
    (ha_bdd : ∃ M, ∀ t ∈ Ioc 0 T, ∀ x ∈ U, ∀ i j, |a t x i j| ≤ M)
    (hb_bdd : ∃ M, ∀ t ∈ Ioc 0 T, ∀ x ∈ U, ∀ i, |b t x i| ≤ M)
    (hc_bdd : ∃ M, ∀ t ∈ Ioc 0 T, ∀ x ∈ U, |c t x| ≤ M)
    (hsub : ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
      ut t x + (-(∑ i, ∑ j, a t x i j *
        iteratedFDeriv ℝ 2 (u t) x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) +
        (∑ i, b t x i * fderiv ℝ (u t) x (EuclideanSpace.single i 1)) +
        c t x * u t x) ≤ 0) :
    ((∀ t ∈ Ioc 0 T, ∀ x ∈ U, c t x = 0) →
      ∃ p ∈ parabolicBoundary U T,
        IsMaxOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2)
          (Icc 0 T ×ˢ closure U) p) ∧
    ((∀ t ∈ Ioc 0 T, ∀ x ∈ U, 0 ≤ c t x) →
      ∀ p ∈ Icc 0 T ×ˢ closure U, ∃ q ∈ parabolicBoundary U T,
        u p.1 p.2 ≤ max (u q.1 q.2) 0)
    := by
  classical
  have _ := ha_cont
  have _ := hb_cont
  have _ := hc_cont
  have _ := ha_bdd
  have _ := hb_bdd
  have _ := hc_bdd
  have hA (t : ℝ) (htm : t ∈ Ioc 0 T) (x : EuclideanSpace ℝ (Fin n)) (hxm : x ∈ U) :
      (a t x).PosSemidef := by
    obtain ⟨θ, hθ, hell⟩ := hell
    exact posSemidef_of_elliptic (hsymm t htm x hxm) hθ.le (hell t htm x hxm)
  have hcritical (t : ℝ) (htm : t ∈ Ioc 0 T)
      (x : EuclideanSpace ℝ (Fin n)) (hxm : x ∈ U)
      (hm : IsLocalMax (u t) x) (hcu : 0 ≤ c t x * u t x) : ut t x ≤ 0 := by
    have hH := weighted_hessian_nonpos (hx t htm x hxm) hm (hA t htm x hxm)
    have hg := hm.fderiv_eq_zero
    have hineq := hsub t htm x hxm
    rw [hg] at hineq
    simp only [zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hineq
    linarith
  have hΓsub : parabolicBoundary U T ⊆ Icc 0 T ×ˢ closure U := by
    rintro ⟨t, x⟩ (⟨ht0, hx0⟩ | ⟨ht0, hx0⟩)
    · simp only [mem_singleton_iff] at ht0
      exact ⟨by rw [ht0]; exact left_mem_Icc.mpr hT.le, hx0⟩
    · exact ⟨ht0, frontier_subset_closure hx0⟩
  have hΓc : IsCompact (parabolicBoundary U T) :=
    (isCompact_singleton.prod hUb.isCompact_closure).union
      (isCompact_Icc.prod (Metric.isCompact_of_isClosed_isBounded isClosed_frontier
        (hUb.closure.subset frontier_subset_closure)))
  have hΓne : (parabolicBoundary U T).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨(0, x), Or.inl ⟨rfl, subset_closure hx⟩⟩
  obtain ⟨q, hq, hqmax⟩ := hΓc.exists_isMaxOn hΓne (hc.mono hΓsub)
  constructor
  · intro hc0
    refine ⟨q, hq, ?_⟩
    exact boundary_bound hT hUb hU hc ht hqmax
      (fun t htm x hxm _ hm => hcritical t htm x hxm hm (by rw [hc0 t htm x hxm]; simp))
  · intro hcn p hp
    refine ⟨q, hq, ?_⟩
    apply boundary_bound hT hUb hU hc ht
      (fun r hr => (hqmax hr).trans (le_max_left _ _)) ?_ p hp
    intro t htm x hxm hup hm
    exact hcritical t htm x hxm hm
      (mul_nonneg (hcn t htm x hxm) ((le_max_right _ _).trans hup.le))

private abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable def residual {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (c d : ℝ) (f : Space n → ℝ) (x : Space n) : ℝ :=
  d + (-(∑ i, ∑ j, a i j * iteratedFDeriv ℝ 2 f x
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) +
    (∑ i, b i * fderiv ℝ f x (EuclideanSpace.single i 1)) + c * f x)

private lemma derivative_bound_of_localMax {n : ℕ} {a : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {c d e : ℝ} {f g : Space n → ℝ} {x : Space n}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hm : IsLocalMax (f + g) x) (ha : a.PosSemidef) (hc : 0 ≤ c * (f x + g x))
    (h₁ : residual a b c d f x ≤ 0) (h₂ : residual a b c e g x ≤ 0) : d + e ≤ 0 := by
  have hadd : residual a b c (d + e) (f + g) x =
      residual a b c d f x + residual a b c e g x := by
    simp only [residual, iteratedFDeriv_add_apply (i := 2) hf hg,
      fderiv_add (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide)),
      add_apply, Pi.add_apply,
      mul_add, Finset.sum_add_distrib]
    ring
  have hle := hadd.trans_le (add_nonpos h₁ h₂)
  have hH := weighted_hessian_nonpos (f := f + g) (hf.add hg) hm ha
  simp only [residual, hm.fderiv_eq_zero, zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, Pi.add_apply] at hle
  linarith

private noncomputable def ballProfile {n : ℕ} (z : Space n) (d : ℝ) (x : Space n) : ℝ :=
  d - ‖x - z‖ ^ 2

private lemma profile_smooth {n : ℕ} (z : Space n) (d k : ℝ) (x : Space n) :
    ContDiffAt ℝ 2 (fun y ↦ k * ballProfile z d y ^ 3) x := by
  have hq := (contDiff_norm_sq (E := Space n) (n := 2) ℝ).comp
    (contDiff_id.sub (contDiff_const (c := z)))
  exact (contDiff_const.mul ((contDiff_const.sub hq).pow 3)).contDiffAt

private lemma ballProfile_hasFDerivAt {n : ℕ} (z : Space n) (d : ℝ) (x : Space n) :
    HasFDerivAt (ballProfile z d) ((-2 : ℝ) • innerSL ℝ (x - z)) x := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z).norm_sq.const_sub d
  have heq : ((-2 : ℝ) • innerSL ℝ (x - z)) =
      -((2 : ℕ) • innerSL ℝ (x - z) ∘L ContinuousLinearMap.id ℝ (Space n)) := by
    ext y
    simp [two_smul]
  rw [heq]
  exact h

private lemma profile_inner_single {n : ℕ} (v : Space n) (i : Fin n) :
    innerSL ℝ v (EuclideanSpace.single i 1) = v i := by
  simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]

private lemma profile_fderiv {n : ℕ} (z : Space n) (d k : ℝ) (x : Space n) :
    fderiv ℝ (fun y ↦ k * ballProfile z d y ^ 3) x =
      (-6 * k * ballProfile z d x ^ 2) • innerSL ℝ (x - z) := by
  rw [(((ballProfile_hasFDerivAt z d x).pow 3).const_mul k).fderiv]
  ext v
  simp [smul_eq_mul]
  ring

private lemma profile_grad {n : ℕ} (z : Space n) (d k : ℝ) (x : Space n) (i : Fin n) :
    fderiv ℝ (fun y ↦ k * ballProfile z d y ^ 3) x (EuclideanSpace.single i 1) =
      -6 * k * ballProfile z d x ^ 2 * (x - z) i := by
  rw [profile_fderiv, smul_apply, profile_inner_single, smul_eq_mul]

private lemma profile_hess {n : ℕ} (z : Space n) (d k : ℝ) (x : Space n) (i j : Fin n) :
    iteratedFDeriv ℝ 2 (fun y ↦ k * ballProfile z d y ^ 3) x
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
      24 * k * ballProfile z d x * (x - z) i * (x - z) j -
        (if i = j then 6 * k * ballProfile z d x ^ 2 else 0) := by
  let L : Space n →L[ℝ] Space n →L[ℝ] ℝ := innerSL ℝ
  have hL : HasFDerivAt (fun y ↦ L (y - z)) L x := by
    simpa [Function.comp_def] using L.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z)
  have hp := (((ballProfile_hasFDerivAt z d x).pow 2).const_mul (-6 * k)).smul hL
  have hh : fderiv ℝ (fun y ↦ (-6 * k * ballProfile z d y ^ 2) • L (y - z)) x = _ := hp.fderiv
  rw [iteratedFDeriv_two_apply, funext (profile_fderiv z d k), hh]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, L, profile_inner_single, smul_eq_mul,
    Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
  erw [profile_inner_single (EuclideanSpace.single i 1) j, profile_inner_single (x - z) j]
  by_cases hij : i = j
  · subst j
    simp
    ring
  · simp [hij, Ne.symm hij]
    ring_nf
    simp

private lemma profile_absorb (s : ℝ) (hs : 0 < s) (d q : ℝ) :
    d * q ≤ d ^ 2 / (4 * s) * q ^ 2 + s := by
  have h : (d * q - s) * (4 * s) ≤ d ^ 2 * q ^ 2 := by
    nlinarith only [sq_nonneg (d * q - 2 * s)]
  calc
    d * q ≤ d ^ 2 * q ^ 2 / (4 * s) + s :=
      sub_le_iff_le_add.mp ((le_div_iff₀ (by positivity)).2 h)
    _ = _ := by ring

private lemma exists_profile_decay (n : ℕ) (θ A B C l R v : ℝ)
    (hθ : 0 < θ) (hl : 0 < l) (hR : 0 < R) :
    ∃ K : ℝ, ∀ (a : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
      (c : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (q : ℝ),
      0 < q → ‖ξ‖ ≤ R → l ≤ q + ‖ξ‖ ^ 2 →
      (∀ i j, |a i j| ≤ A) → (∀ i, |b i| ≤ B) → |c| ≤ C →
      θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a i j * ξ i * ξ j →
      ∀ k : ℝ, 0 < k →
        k * (-K * q ^ 3 + 3 * q ^ 2 * v) +
          (-(∑ i, ∑ j, a i j *
              (24 * k * q * ξ i * ξ j -
                (if i = j then 6 * k * q ^ 2 else 0))) +
            (∑ i, b i * (-6 * k * q ^ 2 * ξ i)) +
            c * (k * q ^ 3)) ≤ 0 := by
  classical
  let s : ℝ := 24 * θ * l
  let d : ℝ := 3 * v + 6 * ((n : ℝ) * A) +
    6 * ((n : ℝ) * (B * R)) + 24 * θ
  let T : ℝ := d ^ 2 / (4 * s)
  have hs : 0 < s := by dsimp [s]; positivity
  refine ⟨C + T, ?_⟩
  intro a b c ξ q hq hξ hlow ha hb hc hE k hk
  let E : ℝ := ∑ i, ∑ j, a i j * ξ i * ξ j
  let tr : ℝ := ∑ i, a i i
  let drift : ℝ := ∑ i, -(b i * ξ i)
  change θ * ‖ξ‖ ^ 2 ≤ E at hE
  have htr : tr ≤ (n : ℝ) * A := by
    calc
      tr ≤ ∑ _i : Fin n, A :=
        Finset.sum_le_sum fun i _ => (le_abs_self (a i i)).trans (ha i i)
      _ = _ := by simp [nsmul_eq_mul]
  have hdrift : drift ≤ (n : ℝ) * (B * R) := by
    calc
      drift ≤ ∑ _i : Fin n, B * R := by
        apply Finset.sum_le_sum
        intro i _
        have hi : ‖ξ i‖ ≤ ‖ξ‖ := PiLp.norm_apply_le ξ i
        have hiR : |ξ i| ≤ R := by
          simpa only [Real.norm_eq_abs] using hi.trans hξ
        calc
          -(b i * ξ i) ≤ |b i * ξ i| := neg_le_abs _
          _ = |b i| * |ξ i| := abs_mul _ _
          _ ≤ |b i| * R := mul_le_mul_of_nonneg_left hiR (abs_nonneg _)
          _ ≤ B * R := mul_le_mul_of_nonneg_right (hb i) hR.le
      _ = _ := by simp [nsmul_eq_mul]
  -- The lower radius and ellipticity supply the constant s in the square bound.
  have hsE : s ≤ 24 * θ * q + 24 * E := by
    dsimp [s]
    nlinarith only [hE, mul_le_mul_of_nonneg_left hlow
      (show 0 ≤ 24 * θ by positivity)]
  have hd : 3 * v + 6 * tr + 6 * drift + 24 * θ ≤ d := by
    dsimp [d]
    linarith only [htr, hdrift]
  have hsq : d * q ≤ T * q ^ 2 + s := profile_absorb s hs d q
  have hc' : c ≤ C := (le_abs_self c).trans hc
  have hscalar :
      (c - (C + T)) * q ^ 2 + (3 * v + 6 * tr + 6 * drift) * q -
        24 * E ≤ 0 := by
    nlinarith only [hsE, hsq, mul_le_mul_of_nonneg_right hd hq.le,
      mul_le_mul_of_nonneg_right hc' (sq_nonneg q)]
  have hprincipal :
      (∑ i, ∑ j, a i j * (24 * k * q * ξ i * ξ j -
        (if i = j then 6 * k * q ^ 2 else 0))) =
      (24 * k * q) * E - (6 * k * q ^ 2) * tr := by
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n,
          ((24 * k * q) * (a i j * ξ i * ξ j) -
            (if i = j then (6 * k * q ^ 2) * a i j else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i = j <;> simp [hij] <;> ring
      _ = _ := by simp [E, tr, Finset.sum_sub_distrib, Finset.mul_sum]
  have hfirst :
      (∑ i, b i * (-6 * k * q ^ 2 * ξ i)) = (6 * k * q ^ 2) * drift := by
    dsimp only [drift]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hprincipal, hfirst]
  calc
    _ = (k * q) * ((c - (C + T)) * q ^ 2 +
          (3 * v + 6 * tr + 6 * drift) * q - 24 * E) := by ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk.le hq.le) hscalar

-- Start with a strict gap near the centre. The cubic profile is negative outside its
-- expanding ball, so the differential inequality for the barrier is needed only inside it.
private lemma strict_on_ball {n : ℕ} {L R M θ A B C : ℝ} {z : Space n}
    {u ut : ℝ → Space n → ℝ} {a : ℝ → Space n → Matrix (Fin n) (Fin n) ℝ}
    {b : ℝ → Space n → Fin n → ℝ} {c : ℝ → Space n → ℝ}
    (hL : 0 < L) (hR : 0 < R) (hθ : 0 < θ)
    (hc : ContinuousOn (Function.uncurry u) (Icc 0 L ×ˢ closure (Metric.ball z R)))
    (hM : ∀ τ ∈ Icc 0 L, ∀ x ∈ Metric.closedBall z R, u τ x ≤ M)
    (hz : ContinuousAt (u 0) z) (hgap : u 0 z < M)
    (hx : ∀ τ ∈ Ioc 0 L, ∀ x ∈ Metric.ball z R, ContDiffAt ℝ 2 (u τ) x)
    (ht : ∀ τ ∈ Ioc 0 L, ∀ x ∈ Metric.ball z R,
      HasDerivWithinAt (fun r ↦ u r x) (ut τ x) (Iic τ) τ)
    (hdata : ∀ τ ∈ Ioc 0 L, ∀ x ∈ Metric.ball z R,
      (a τ x).PosSemidef ∧ 0 ≤ c τ x ∧ 0 ≤ c τ x * M ∧
      (∀ i j, |a τ x i j| ≤ A) ∧ (∀ i, |b τ x i| ≤ B) ∧ |c τ x| ≤ C ∧
      (∀ ξ : Space n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a τ x i j * ξ i * ξ j) ∧
      residual (a τ x) (b τ x) (c τ x) (ut τ x) (u τ) x ≤ 0) :
    ∀ y ∈ Metric.ball z R, u L y < M := by
  obtain ⟨m, hzm, hm⟩ := exists_between hgap
  obtain ⟨ρ, hρ, hsmall⟩ := Metric.mem_nhds_iff.mp (hz (Iio_mem_nhds hzm))
  let r := min ρ R
  have hr : 0 < r := lt_min hρ hR
  have hrR : r ≤ R := min_le_right _ _
  let v := (R ^ 2 - r ^ 2) / L
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hr.le hrR 2)) hL.le
  let d := fun τ : ℝ ↦ r ^ 2 + v * τ
  have hdL : d L = R ^ 2 := by simp [d, v, hL.ne']
  have hd_le {τ} (hτ : τ ≤ L) : d τ ≤ R ^ 2 := by
    rw [← hdL]; dsimp [d]; linarith [mul_le_mul_of_nonneg_left hτ hv]
  obtain ⟨K, hK⟩ := exists_profile_decay n θ A B C (r ^ 2) R v hθ (by positivity) hR
  let ε := (M - m) / (r ^ 2) ^ 3
  have hε : 0 < ε := div_pos (sub_pos.mpr hm) (by positivity)
  have hscale : ε * (r ^ 2) ^ 3 = M - m := div_mul_cancel₀ _ (by positivity)
  let k := fun τ : ℝ ↦ ε * Real.exp (-K * τ)
  have hk (τ) : 0 < k τ := mul_pos hε (Real.exp_pos _)
  let w := fun τ x ↦ k τ * ballProfile z (d τ) x ^ 3
  let wt := fun τ x ↦ k τ * (-K * ballProfile z (d τ) x ^ 3 + 3 * ballProfile z (d τ) x ^ 2 * v)
  have hwc : Continuous (Function.uncurry w) := by
    unfold Function.uncurry w k ballProfile d
    fun_prop
  have hwt (τ x) : HasDerivAt (fun s ↦ w s x) (wt τ x) τ := by
    have h₁ := (((hasDerivAt_id τ).const_mul (-K)).exp).const_mul ε
    have h₂ := ((((hasDerivAt_id τ).const_mul v).const_add (r ^ 2)).sub_const (‖x - z‖ ^ 2)).pow 3
    apply (h₁.mul h₂).congr_deriv
    simp [wt, k, d, ballProfile]
    ring
  have bot (x) (hxR : x ∈ Metric.closedBall z R) : u 0 x + w 0 x ≤ M := by
    have hw : w 0 x = ε * (r ^ 2 - ‖x - z‖ ^ 2) ^ 3 := by simp [w, k, ballProfile, d]
    rw [hw]
    by_cases h : 0 < r ^ 2 - ‖x - z‖ ^ 2
    · have hdist : ‖x - z‖ < r := by nlinarith [norm_nonneg (x - z)]
      have hum : u 0 x < m := hsmall (Metric.mem_ball.mpr (by
        rw [dist_eq_norm]; exact hdist.trans_le (min_le_left _ _)))
      have hpow := pow_le_pow_left₀ h.le (sub_le_self (r ^ 2) (sq_nonneg ‖x - z‖)) 3
      linarith [mul_le_mul_of_nonneg_left hpow hε.le]
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hε.le
        (Odd.pow_nonpos (by decide : Odd 3) (le_of_not_gt h)))).trans
        (hM 0 ⟨le_rfl, hL.le⟩ x hxR)
  have hbound := boundary_bound (U := Metric.ball z R) (u := fun τ ↦ u τ + w τ)
    (ut := fun τ x ↦ ut τ x + wt τ x) (m := M) hL Metric.isBounded_ball Metric.isOpen_ball
    (hc.add hwc.continuousOn) (fun τ hτ x hxR ↦ (ht τ hτ x hxR).add (hwt τ x).hasDerivWithinAt)
  have hcomp : ∀ p ∈ Icc 0 L ×ˢ closure (Metric.ball z R), u p.1 p.2 + w p.1 p.2 ≤ M := by
    apply hbound
    · rintro ⟨τ, x⟩ (⟨rfl, hxR⟩ | ⟨hτ, hxR⟩)
      · exact bot x (closure_ball z hR.ne' ▸ hxR)
      · have he := Metric.mem_sphere.mp (Metric.frontier_ball_subset_sphere hxR)
        rw [dist_eq_norm] at he
        have hw : w τ x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hk τ).le
          ((by decide : Odd 3).pow_nonpos (show ballProfile z (d τ) x ≤ 0 by
            unfold ballProfile; rw [he]; exact sub_nonpos.mpr (hd_le hτ.2)))
        exact (add_le_of_nonpos_right hw).trans (hM τ hτ x (Metric.mem_closedBall.mpr
          (Metric.mem_sphere.mp (Metric.frontier_ball_subset_sphere hxR)).le))
    · intro τ hτ x hxR hbig hloc
      have hu := hM τ ⟨hτ.1.le, hτ.2⟩ x (Metric.ball_subset_closedBall hxR)
      have hw : 0 < w τ x := by change M < u τ x + w τ x at hbig; linarith
      let q := ballProfile z (d τ) x
      have hq : 0 < q := (by decide : Odd 3).pow_pos_iff.mp ((mul_pos_iff_of_pos_left (hk τ)).mp hw)
      obtain ⟨ha, hc₀, hcM, hab, hbb, hcb, hell, hsub⟩ := hdata τ hτ x hxR
      apply derivative_bound_of_localMax (hx τ hτ x hxR) (profile_smooth z (d τ) (k τ) x)
        hloc ha (hcM.trans (mul_le_mul_of_nonneg_left hbig.le hc₀)) hsub
      have hnorm : ‖x - z‖ ≤ R := by simpa [← dist_eq_norm] using (Metric.mem_ball.mp hxR).le
      have hlow : r ^ 2 ≤ q + ‖x - z‖ ^ 2 := by
        dsimp [q, ballProfile, d]; linarith [mul_nonneg hv hτ.1.le]
      simpa only [residual, w, wt, profile_hess, profile_grad, q] using
        hK (a τ x) (b τ x) (c τ x) (x - z) q hq hnorm hlow hab hbb hcb (hell _) (k τ) (hk τ)
  intro y hy
  have hpos : 0 < ballProfile z (d L) y := by
    have h := Metric.mem_ball.mp hy
    rw [dist_eq_norm] at h
    unfold ballProfile; rw [hdL]; nlinarith [norm_nonneg (y - z)]
  have hw := mul_pos (hk L) (pow_pos hpos 3)
  exact lt_of_lt_of_le (lt_add_of_pos_right _ hw)
    (hcomp (L, y) ⟨⟨hL.le, le_rfl⟩, subset_closure hy⟩)

private lemma constant_of_ball_propagation
    {E : Type*} [PseudoMetricSpace E] {U : Set E}
    {u : ℝ → E → ℝ} {T t₀ : ℝ} {x₀ : E}
    (hU : IsOpen U) (hconnected : IsConnected U)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ closure U))
    (hx₀ : x₀ ∈ U) (ht₀ : t₀ ∈ Ioc 0 T)
    (hmax : ∀ t ∈ Ioc 0 T, ∀ x ∈ U, u t x ≤ u t₀ x₀)
    (hprop : ∀ s ∈ Ioc 0 T, ∀ t ∈ Ioc s T, ∀ z ∈ U,
      ∀ R > 0, Metric.closedBall z R ⊆ U → u s z < u t₀ x₀ →
        ∀ y ∈ Metric.ball z R, u t y < u t₀ x₀) :
    ∀ t ∈ Ioc 0 t₀, ∀ x ∈ U, u t x = u t₀ x₀ := by
  classical
  let V : Set E := {z | z ∈ U ∧ ∃ s ∈ Ioo 0 t₀, u s z < u t₀ x₀}
  -- Use only part of the remaining time, so the new point still lies in V.
  have move {z y : E} {R : ℝ} (hz : z ∈ V) (hR : 0 < R)
      (hball : Metric.closedBall z R ⊆ U) (hy : y ∈ Metric.ball z R) :
      y ∈ V := by
    obtain ⟨hzU, s, hs, hlt⟩ := hz
    obtain ⟨r, hsr, hrt⟩ := exists_between hs.2
    refine ⟨hball (Metric.ball_subset_closedBall hy), r,
      ⟨hs.1.trans hsr, hrt⟩, ?_⟩
    exact hprop s ⟨hs.1, hs.2.le.trans ht₀.2⟩
      r ⟨hsr, hrt.le.trans ht₀.2⟩ z hzU R hR hball hlt y hy
  have hlocal (z : E) (hz : z ∈ U) :
      ∃ r > 0, ∀ y ∈ Metric.ball z r, y ∈ U ∧ (y ∈ V ↔ z ∈ V) := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hz
    have hsmall := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
    refine ⟨ε / 2, half_pos hε, fun y hy ↦ ⟨hsmall (Metric.ball_subset_closedBall hy), ?_⟩⟩
    have hball' : Metric.closedBall y (ε / 2) ⊆ U :=
      (Metric.closedBall_subset_ball' (by linarith [Metric.mem_ball.mp hy])).trans hball
    exact ⟨fun h ↦ move h (half_pos hε) hball' (Metric.mem_ball_comm.mp hy),
      fun h ↦ move h (half_pos hε) hsmall hy⟩
  have hopenV : IsOpen V := by
    refine Metric.isOpen_iff.mpr fun z hz ↦ ?_
    obtain ⟨r, hr, hloc⟩ := hlocal z hz.1
    exact ⟨r, hr, fun y hy ↦ (hloc y hy).2.mpr hz⟩
  have hopenD : IsOpen (U \ V) := by
    refine Metric.isOpen_iff.mpr fun z hz ↦ ?_
    obtain ⟨r, hr, hloc⟩ := hlocal z hz.1
    exact ⟨r, hr, fun y hy ↦ ⟨(hloc y hy).1, hz.2 ∘ (hloc y hy).2.mp⟩⟩
  -- A strict witness at the maximizing point would persist up to the maximum time.
  have hxnot : x₀ ∉ V := by
    rintro ⟨_, s, hs, hlt⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    have hsml := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
    exact (lt_irrefl _) (hprop s ⟨hs.1, hs.2.le.trans ht₀.2⟩ t₀ ⟨hs.2, ht₀.2⟩
      x₀ hx₀ _ (half_pos hε) hsml hlt _ (Metric.mem_ball_self (half_pos hε)))
  have hnone : U ⊆ U \ V := hconnected.isPreconnected.subset_left_of_subset_union
    hopenD hopenV (by exact Set.disjoint_sdiff_left) (by grind) ⟨x₀, hx₀, hx₀, hxnot⟩
  intro t ht x hx
  have heq : EqOn (fun s ↦ u s x) (fun _ ↦ u t₀ x₀) (Ioo 0 t₀) := by
    intro s hs
    apply (hmax s ⟨hs.1, hs.2.le.trans ht₀.2⟩ x hx).eq_of_not_lt
    exact fun h ↦ (hnone hx).2 ⟨hx, s, hs, h⟩
  have htime : ContinuousOn (fun s ↦ u s x) (Icc 0 t₀) :=
    hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs ↦ ⟨⟨hs.1, hs.2.trans ht₀.2⟩, subset_closure hx⟩)
  exact heq.of_subset_closure htime continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo ht₀.1.ne]) ⟨ht.1.le, ht.2⟩

def topInclusiveCylinder {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
  {p | (p.2, p.1) ∈ MathlibExt.Analysis.PDE.NeumannCylinder.cylinder U T} ∪
    ({T} ×ˢ U)

/-- **Strong maximum principle for uniformly parabolic operators.** Let `U ⊆ ℝⁿ` be bounded,
connected and open, and let `T > 0`. Use time-first coordinates: `U_T = (0, T] × U`, obtained
from `NeumannCylinder.cylinder U T` by exchanging coordinates and adjoining the terminal slice,
and the closed cylinder is `[0, T] × closure U`.
Let `Lu = -∑ᵢⱼ aⁱʲ u_{xᵢxⱼ} + ∑ᵢ bⁱ u_{xᵢ} + c u`, with symmetric uniformly elliptic `a`
and continuous bounded coefficients on `U_T`. Suppose `u ∈ C^{2,1}(U_T) ∩ C(closure U_T)` and
`u_t + Lu ≤ 0` there. Here `C^{2,1}` means that spatial slices are `C²` and the spatial first
and second derivatives and the left time derivative `ut` are jointly continuous on `U_T`;
time differentiation is from the left, including at `T`.
If `u` attains its global maximum `M = u t₀ x₀` over the closed cylinder at `x₀ ∈ U` and
`0 < t₀ ≤ T`, then `u t x = M` for all `x ∈ U` and `0 < t ≤ t₀`, provided either `c ≡ 0`
(with no restriction on the sign of `M`) or `c ≥ 0` and `M ≥ 0`.

Sources: L. Nirenberg, “A strong maximum principle for parabolic equations”,
*Comm. Pure Appl. Math.* 6 (1953), Theorems 1 and 2, pp. 167–177,
https://doi.org/10.1002/cpa.3160060202; L. C. Evans, *Partial Differential Equations*,
2nd ed., AMS, 2010, §7.1.4, Theorems 11 and 12, pp. 394–397,
https://doi.org/10.1090/gsm/019. -/
theorem strong_maximum_principle
    {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
    (hT : 0 < T) (hUb : Bornology.IsBounded U) (hU : IsOpen U)
    (hconnected : IsConnected U)
    {u ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2)
      (Icc 0 T ×ˢ closure U))
    (hx : ∀ t ∈ Ioc 0 T, ∀ x ∈ U, ContDiffAt ℝ 2 (u t) x)
    (ht : ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
      HasDerivWithinAt (fun s => u s x) (ut t x) (Iic t) t)
    (hDx_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => fderiv ℝ (u p.1) p.2)
      (topInclusiveCylinder U T))
    (hDxx_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => iteratedFDeriv ℝ 2 (u p.1) p.2)
      (topInclusiveCylinder U T))
    (hut_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => ut p.1 p.2)
      (topInclusiveCylinder U T))
    (hsymm : ∀ t ∈ Ioc 0 T, ∀ x ∈ U, (a t x).IsSymm)
    (hell : ∃ θ > 0, ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a t x i j * ξ i * ξ j)
    (ha_cont : ∀ i j, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => a p.1 p.2 i j)
      (topInclusiveCylinder U T))
    (hb_cont : ∀ i, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => b p.1 p.2 i)
      (topInclusiveCylinder U T))
    (hc_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) => c p.1 p.2)
      (topInclusiveCylinder U T))
    (ha_bdd : ∃ A, ∀ t ∈ Ioc 0 T, ∀ x ∈ U, ∀ i j, |a t x i j| ≤ A)
    (hb_bdd : ∃ B, ∀ t ∈ Ioc 0 T, ∀ x ∈ U, ∀ i, |b t x i| ≤ B)
    (hc_bdd : ∃ C, ∀ t ∈ Ioc 0 T, ∀ x ∈ U, |c t x| ≤ C)
    (hsub : ∀ t ∈ Ioc 0 T, ∀ x ∈ U,
      ut t x + (-(∑ i, ∑ j, a t x i j *
        iteratedFDeriv ℝ 2 (u t) x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) +
        (∑ i, b t x i * fderiv ℝ (u t) x (EuclideanSpace.single i 1)) +
        c t x * u t x) ≤ 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hx₀ : x₀ ∈ U) (ht₀ : t₀ ∈ Ioc 0 T)
    (hmax : IsMaxOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => u p.1 p.2)
      (Icc 0 T ×ˢ closure U) (t₀, x₀))
    (hzero_or_nonneg : (∀ t ∈ Ioc 0 T, ∀ x ∈ U, c t x = 0) ∨
      ((∀ t ∈ Ioc 0 T, ∀ x ∈ U, 0 ≤ c t x) ∧ 0 ≤ u t₀ x₀)) :
    ∀ t ∈ Ioc 0 t₀, ∀ x ∈ U, u t x = u t₀ x₀ := by
  -- The comparison uses only the local spatial regularity, left time derivatives,
  -- coefficient bounds and ellipticity; no bound on the size of U is needed.
  have _ := hT
  have _ := hUb
  have _ := hDx_cont
  have _ := hDxx_cont
  have _ := hut_cont
  have _ := ha_cont
  have _ := hb_cont
  have _ := hc_cont
  obtain ⟨θ, hθ, hell⟩ := hell
  obtain ⟨A, hA⟩ := ha_bdd
  obtain ⟨B, hB⟩ := hb_bdd
  obtain ⟨C, hC⟩ := hc_bdd
  have huM {t : ℝ} (htm : t ∈ Icc 0 T) {x : Space n} (hxm : x ∈ U) : u t x ≤ u t₀ x₀ :=
    hmax (show (t, x) ∈ Icc 0 T ×ˢ closure U from ⟨htm, subset_closure hxm⟩)
  apply constant_of_ball_propagation hU hconnected hu_cont hx₀ ht₀
    (fun _ ht _ hx ↦ huM ⟨ht.1.le, ht.2⟩ hx)
  intro s hs t ht' z hz R hR hRU hgap y hy
  have hL : 0 < t - s := sub_pos.mpr ht'.1
  have hτ {τ} (h : τ ∈ Icc 0 (t - s)) : s + τ ∈ Ioc 0 T :=
    ⟨by linarith [hs.1, h.1], by linarith [h.2, ht'.2]⟩
  have hcc : ContinuousOn (fun p : ℝ × Space n ↦ u (s + p.1) p.2)
      (Icc 0 (t - s) ×ˢ closure (Metric.ball z R)) := by
    apply hu_cont.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
    intro p hp
    exact ⟨⟨(hτ hp.1).1.le, (hτ hp.1).2⟩, subset_closure (hRU (closure_ball z hR.ne' ▸ hp.2))⟩
  have hbound := strict_on_ball (M := u t₀ x₀) (A := A) (B := B) (C := C)
    (a := fun τ ↦ a (s + τ)) (b := fun τ ↦ b (s + τ)) (c := fun τ ↦ c (s + τ))
    (u := fun τ ↦ u (s + τ)) (ut := fun τ ↦ ut (s + τ)) hL hR hθ hcc
    (fun _ hτ' _ hxm ↦ huM ⟨(hτ hτ').1.le, (hτ hτ').2⟩ (hRU hxm))
    (by simpa using (hx s hs z hz).continuousAt) (by simpa using hgap)
    (fun _ hτ' _ hxR ↦ hx _ (hτ ⟨hτ'.1.le, hτ'.2⟩) _ (hRU (Metric.ball_subset_closedBall hxR)))
  have hlocal : ∀ y ∈ Metric.ball z R, u (s + (t - s)) y < u t₀ x₀ := by
    apply hbound
    · intro τ hτ' x hxR
      have hd := ht _ (hτ ⟨hτ'.1.le, hτ'.2⟩) _ (hRU (Metric.ball_subset_closedBall hxR))
      have hmap : MapsTo (fun r ↦ s + r) (Iic τ) (Iic (s + τ)) := fun r hr ↦ by
        change s + r ≤ s + τ
        exact add_le_add (le_refl _) hr
      simpa [Function.comp_def] using
        hd.comp τ ((hasDerivAt_id τ).const_add s).hasDerivWithinAt hmap
    · intro τ hτ' x hxR
      have htime := hτ ⟨hτ'.1.le, hτ'.2⟩
      have hspace := hRU (Metric.ball_subset_closedBall hxR)
      have hc : 0 ≤ c (s + τ) x ∧ 0 ≤ c (s + τ) x * u t₀ x₀ := by
        rcases hzero_or_nonneg with h | ⟨h, hM⟩
        · simp [h _ htime _ hspace]
        · exact ⟨h _ htime _ hspace, mul_nonneg (h _ htime _ hspace) hM⟩
      exact ⟨posSemidef_of_elliptic (hsymm _ htime _ hspace) hθ.le (hell _ htime _ hspace),
        hc.1, hc.2, hA _ htime _ hspace, hB _ htime _ hspace, hC _ htime _ hspace,
        hell _ htime _ hspace, hsub _ htime _ hspace⟩
  simpa using hlocal y hy

end MathlibExt.Analysis.UniformlyParabolicMaximumPrinciple
