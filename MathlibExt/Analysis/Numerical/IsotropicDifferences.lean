/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Calculus.TaylorLittleoRemainder
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Isotropic centered differences

A finite weighted sum of symmetric second differences converges to the corresponding sum
of directional Hessians. In the plane it agrees to leading order with the five-point
Laplacian for every locally $C^2$ function exactly when its matrix of second moments is the
identity. Directions may repeat and weights may have either sign.
-/

public section

open Filter Asymptotics Set
open MathlibExt.Analysis.Calculus.TaylorLittleoRemainderWanted
open scoped Topology

namespace IsotropicDifferences

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
local notation "D[" f ", " p ", " v "]" =>
  (fun t : ℝ => (f (p + t • v) + f (p - t • v) - 2 * f p) / t ^ 2)
local notation:max "H " f:arg => (fderiv ℝ (fderiv ℝ f))

private theorem ray {f : E → ℝ} {p : E} (hc : ContDiffAt ℝ 2 f p) (v : E) :
    Tendsto (fun t : ℝ => (f (p + t • v) - f p - t * fderiv ℝ f p v -
      t ^ 2 / 2 * H f p v v) / t ^ 2) (𝓝 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := by
    have hf : Continuous (fun t : ℝ => p + t • v) := by fun_prop
    simpa using (hf.tendsto 0)
  have h := (taylor_isLittleO_multivariable (n := 2) hc).comp_tendsto ht
  have hh : (fun t : ℝ => f (p + t • v) - f p - t * fderiv ℝ f p v - t ^ 2 / 2 * H f p v v)
      =o[𝓝 0] (fun t : ℝ => ‖v‖ ^ 2 * t ^ 2) := by
    refine h.congr' (.of_forall fun t => ?_) (.of_forall fun t => ?_)
    · simp [Finset.sum_range_succ, iteratedFDeriv_two_apply,
        iteratedFDeriv_one_apply, Nat.factorial, smul_eq_mul]; ring
    · simp [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
  exact hh.of_const_mul_right.tendsto_div_nhds_zero

private theorem central {f : E → ℝ} {p : E} (hc : ContDiffAt ℝ 2 f p) (v : E) :
    Tendsto (D[f, p, v]) (𝓝[≠] 0) (𝓝 (H f p v v)) := by
  have h := ((ray hc v).add (ray hc (-v))).add (tendsto_const_nhds (x := H f p v v))
  rw [zero_add, zero_add] at h
  apply (h.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  simp only [smul_neg, map_neg, neg_apply, neg_neg, ← sub_eq_add_neg]
  field_simp [ht]; ring

/-- **Limit of weighted symmetric second differences.**
Let $f:E\to\mathbb R$ be twice continuously differentiable near $p$ in a real normed space.
For a finite family of directions $v_i\in E$ and real weights $w_i$, put
$D_t(v)=(f(p+tv)+f(p-tv)-2f(p))/t^2$ for $t\ne0$. Then $\sum_i w_iD_t(v_i)$ converges as
$t\to0$ to $\sum_i w_i D^2f(p)[v_i,v_i]$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.6, Exercise
8.6.5, p. 62, asks for the limit for the two planar coordinate directions with unit weights.
The finite weighted family on a real normed space is the generalization proved here. -/
theorem weighted_limit {f : E → ℝ} {p : E} (hc : ContDiffAt ℝ 2 f p) (v : ι → E) (w : ι → ℝ) :
    Tendsto (fun t => ∑ i, w i * D[f, p, v i] t) (𝓝[≠] 0) (𝓝 (∑ i, w i * H f p (v i) (v i))) :=
  tendsto_finsetSum _ fun i _ => (central hc (v i)).const_mul _

local notation "e" => ((1, 0) : ℝ × ℝ)
local notation "u" => ((0, 1) : ℝ × ℝ)

private theorem expand (B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ) :
    B v v = v.1 ^ 2 * B e e + (v.1 * v.2) * (B e u + B u e) + v.2 ^ 2 * B u u := by
  have h : v = v.1 • e + v.2 • u := by ext <;> simp
  conv_lhs => rw [h]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul]; ring

private theorem moment_test (v : ι → ℝ × ℝ) (w : ι → ℝ) (L M : (ℝ × ℝ) →L[ℝ] ℝ)
    (h : Tendsto (fun t => (∑ i, w i * D[(fun z => L z * M z), 0, v i] t) -
      (D[(fun z => L z * M z), 0, e] t + D[(fun z => L z * M z), 0, u] t)) (𝓝[≠] 0) (𝓝 0)) :
    (∑ i, w i * (L (v i) * M (v i))) = L e * M e + L u * M u := by
  have hD (a : ℝ × ℝ) {t : ℝ} (ht : t ≠ 0) :
      D[(fun z => L z * M z), 0, a] t = 2 * (L a * M a) := by
    simp only [zero_add, zero_sub, map_neg, map_smul, map_zero, smul_eq_mul]; field_simp; ring
  have h' : Tendsto (fun _ : ℝ =>
      2 * ((∑ i, w i * (L (v i) * M (v i))) - (L e * M e + L u * M u)))
      (𝓝[≠] 0) (𝓝 0) := by
    apply h.congr'; filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht; simp_rw [hD _ ht]; simp [Finset.mul_sum, mul_sub, mul_add]; ring_nf
  have he := tendsto_nhds_unique h' tendsto_const_nhds; linarith

/-- **Planar stencils consistent with the Laplacian are exactly the isotropic ones.**
For finitely many planar vectors $v_i=(a_i,b_i)$ and real weights $w_i$, let
$D_t(v)=(f(p+tv)+f(p-tv)-2f(p))/t^2$. The weighted sum $\sum_iw_iD_t(v_i)$ differs from
the coordinate stencil $D_t((1,0))+D_t((0,1))$ by a quantity tending to zero as $t\to0$
for every real-valued $f$ twice continuously differentiable near each tested point $p$
if and only if $\sum_i w_i a_i^2=\sum_i w_i b_i^2=1$ and $\sum_i w_i a_i b_i=0$.

Source: proved here. -/
theorem isotropic_iff (v : ι → ℝ × ℝ) (w : ι → ℝ) :
    (∀ (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ), ContDiffAt ℝ 2 f p →
      Tendsto (fun t => (∑ i, w i * D[f, p, v i] t) - (D[f, p, e] t + D[f, p, u] t))
        (𝓝[≠] 0) (𝓝 0)) ↔
      (∑ i, w i * (v i).1 ^ 2) = 1 ∧ (∑ i, w i * (v i).2 ^ 2) = 1 ∧
        (∑ i, w i * ((v i).1 * (v i).2)) = 0 := by
  constructor
  · intro hall
    have test (L M : (ℝ × ℝ) →L[ℝ] ℝ) :
        (∑ i, w i * (L (v i) * M (v i))) = L e * M e + L u * M u := by
      apply moment_test v w L M
      apply hall (fun z => L z * M z) 0
      exact (L.contDiff.mul M.contDiff).contDiffAt
    let L := ContinuousLinearMap.fst ℝ ℝ ℝ; let M := ContinuousLinearMap.snd ℝ ℝ ℝ
    exact ⟨by simpa [L, sq] using test L L, by simpa [M, sq] using test M M,
      by simpa [L, M] using test L M⟩
  · rintro ⟨ha, hb, hab⟩ f p hc
    have he : (∑ i, w i * H f p (v i) (v i)) = H f p e e + H f p u u := by
      calc
        _ = ∑ i, ((w i * (v i).1 ^ 2) * H f p e e +
            (w i * ((v i).1 * (v i).2)) * (H f p e u + H f p u e) +
            (w i * (v i).2 ^ 2) * H f p u u) := Finset.sum_congr rfl fun i _ => by
              rw [expand (H f p) (v i)]; ring
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ha, hb, hab]; ring
    simpa only [he, sub_self] using (weighted_limit hc v w).sub ((central hc e).add (central hc u))

end IsotropicDifferences
