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
public import MathlibExt.Analysis.PDE.HeatMaximumPrinciple

import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Weak maximum principle for second-order uniformly parabolic operators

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
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (hsymm t htm x hxm)) ?_
    intro ξ
    obtain ⟨θ, hθ, hell⟩ := hell
    have hq := (mul_nonneg hθ.le (sq_nonneg ‖WithLp.toLp 2 ξ‖)).trans
      (hell t htm x hxm (WithLp.toLp 2 ξ))
    convert hq using 1
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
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

end MathlibExt.Analysis.UniformlyParabolicMaximumPrinciple
