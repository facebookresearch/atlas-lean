/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Multiset.Fintype
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Malik's refinement of the Erdős–Lax derivative inequality -/

public noncomputable section
namespace Polynomial
open Real Finset Metric
local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
namespace Malik

private lemma eval_circle (p : ℂ[X]) (x : AddCircle (2 * π)) :
    p.toAddCircle x = p.eval (x.toCircle : ℂ) := by
  simp [toAddCircle, aeval_continuousMap_apply]

private lemma boundary (p : ℂ[X]) {z : ℂ} (hz : ‖z‖ = 1) : ‖p.eval z‖ ≤ ‖p.toAddCircle‖ := by
  let c : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  obtain ⟨x, hx⟩ := (AddCircle.homeomorphCircle (T := 2 * π) Real.two_pi_pos.ne').surjective c
  rw [AddCircle.homeomorphCircle_apply] at hx
  have e : (x.toCircle : ℂ) = z := congrArg (fun w : Circle ↦ (w : ℂ)) hx
  simpa only [eval_circle, e] using p.toAddCircle.norm_coe_le_norm x

private lemma disk_bound (p : ℂ[X]) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖p.eval z‖ ≤ ‖p.toAddCircle‖ := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1) isBounded_ball
    p.differentiable.diffContOnCl
  · intro w hw; apply boundary; simpa [frontier_ball _ one_ne_zero] using hw
  · simpa [closure_ball _ one_ne_zero] using hz

private lemma sub_sq (d : ℝ) (v : ℂ) : ‖(d : ℂ) - v‖ ^ 2 = d ^ 2 - 2 * d * v.re + ‖v‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring

-- Sum the quadratic inequalities defining the Apollonius disk (half-plane when ρ=1).
private lemma sum_comparison {ι : Type*} [Fintype ι] (u : ι → ℂ) (ρ : ℝ) (hr : 1 ≤ ρ)
    (hyp : ∀ i, ρ * ‖u i‖ ≤ ‖1 - u i‖) :
    ρ * ‖∑ i, u i‖ ≤ ‖(Fintype.card ι : ℂ) - ∑ i, u i‖ := by
  let d : ℝ := Fintype.card ι
  have dn : 0 ≤ d := Nat.cast_nonneg _
  have c : 0 ≤ ρ ^ 2 - 1 := by nlinarith [(sq_le_sq₀ zero_le_one (by linarith)).mpr hr]
  have hi (i : ι) : (ρ ^ 2 - 1) * ‖u i‖ ^ 2 + 2 * (u i).re ≤ 1 := by
    have e := (sq_le_sq₀ (mul_nonneg (by linarith) (norm_nonneg _)) (norm_nonneg _)).mpr (hyp i)
    have id := sub_sq 1 (u i); norm_num only [Complex.ofReal_one, one_pow, mul_one] at id
    rw [mul_pow, id] at e; linarith
  have s := sum_le_sum (s := univ) (fun i _ ↦ hi i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← Complex.re_sum] at s
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at s
  have v : ‖∑ i, u i‖ ^ 2 ≤ d * ∑ i, ‖u i‖ ^ 2 := by
    calc
      _ ≤ (∑ i, ‖u i‖) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr
        (norm_sum_le ..)
      _ ≤ _ := by simpa [d] using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i ↦ ‖u i‖)
  change ρ * _ ≤ ‖(d : ℂ) - _‖
  apply (sq_le_sq₀ (mul_nonneg (by linarith) (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow, sub_sq]; change _ ≤ d at s
  nlinarith only [mul_le_mul_of_nonneg_left v c, mul_le_mul_of_nonneg_left s dn]

private lemma compare (p : ℂ[X]) (hd : 0 < p.natDegree) (ρ : ℝ) (hr : 1 ≤ ρ)
    (outside : ∀ w ∈ p.roots, ρ ≤ ‖w‖) (z : ℂ) (hz : ‖z‖ = 1) :
    ρ * ‖p.derivative.eval z‖ ≤ ‖p.natDegree * p.eval z - z * p.derivative.eval z‖ := by
  classical
  by_cases root : p.eval z = 0
  · have le := outside z ((mem_roots (ne_zero_of_natDegree_gt hd)).mpr root)
    rw [hz] at le; simp [le_antisymm le hr, root, hz]
  let s := p.roots
  let u (i : s) := z / (z - (i : ℂ))
  have card : Fintype.card s = p.natDegree := by
    rw [Multiset.card_coe, ← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  have h (i : s) : ρ * ‖u i‖ ≤ ‖1 - u i‖ := by
    have mem : (i : ℂ) ∈ p.roots := Multiset.count_pos.mp (Nat.zero_lt_of_lt i.2.isLt)
    have ne : z - (i : ℂ) ≠ 0 := sub_ne_zero.mpr fun eq ↦
      root (eq ▸ (isRoot_of_mem_roots mem).eq_zero)
    have e : 1 - u i = -(i : ℂ) / (z - (i : ℂ)) := by dsimp [u]; field_simp; ring
    rw [e]; simp only [u, norm_div, norm_neg, hz, mul_one_div]
    exact div_le_div_of_nonneg_right (outside _ mem) (norm_nonneg _)
  have comp := sum_comparison u ρ hr h; rw [card] at comp
  let S := ∑ i, u i
  have e : z * p.derivative.eval z = p.eval z * S := by
    rw [(IsAlgClosed.splits p).eval_derivative_eq_eval_mul_sum root, mul_left_comm]
    congr 1; rw [← Multiset.sum_map_mul_left]
    change (s.map _).sum = (univ.val.map (fun i : s ↦ u i)).sum
    dsimp only [u]; simp only [div_eq_mul_inv, one_mul]
    rw [Multiset.map_univ s (fun w : ℂ ↦ z * (z - w)⁻¹)]
  have a : ‖p.eval z‖ * ‖S‖ = ‖p.derivative.eval z‖ := by
    rw [← norm_mul, ← e, norm_mul, hz, one_mul]
  have b : p.natDegree * p.eval z - z * p.derivative.eval z = p.eval z * (p.natDegree - S) := by
    rw [e]; ring
  rw [b, norm_mul, ← a, mul_left_comm]; exact mul_le_mul_of_nonneg_left comp (norm_nonneg _)

-- If the open disk with center c and radius r>0 misses every point outside the disk of
-- radius M, its outer radial extent is at most M.
private lemma radial {c : ℂ} {r M : ℝ} (hr : 0 < r)
    (h : ∀ w : ℂ, M < ‖w‖ → r ≤ ‖c - w‖) : ‖c‖ + r ≤ M := by
  by_contra! out
  obtain ⟨t, lo, hi⟩ := exists_between (show max 0 (M - ‖c‖) < r from max_lt hr (by linarith))
  have tp := (le_max_left _ _).trans_lt lo
  obtain ⟨v, hv, rep⟩ : ∃ v : ℂ, ‖v‖ = 1 ∧ (‖c‖ : ℂ) * v = c := by
    by_cases nc : c = 0
    · exact ⟨1, norm_one, by simp [nc]⟩
    · have n := (norm_pos_iff.mpr nc).ne'
      exact ⟨c / (‖c‖ : ℂ), by simp [n], by field_simp [n]⟩
  let w : ℂ := ((‖c‖ + t : ℝ) : ℂ) * v
  have wn : ‖w‖ = ‖c‖ + t := by
    dsimp only [w]; rw [norm_mul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (norm_nonneg c) tp.le)]
  have diff : c - w = -(t : ℂ) * v := by dsimp only [w]; push_cast; rw [add_mul, rep]; ring
  have bound := h w (by rw [wn]; linarith [(le_max_right _ _).trans_lt lo])
  rw [diff, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos tp, hv,
    mul_one] at bound
  linarith

private lemma circle_sum (p : ℂ[X]) (hd : 0 < p.natDegree) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖p.derivative.eval z‖ + ‖p.natDegree * p.eval z - z * p.derivative.eval z‖ ≤
      p.natDegree * ‖p.toAddCircle‖ := by
  let d : ℂ := p.natDegree
  have dp : (0 : ℝ) < p.natDegree := by exact_mod_cast hd
  have dn : d ≠ 0 := by dsimp [d]; exact_mod_cast hd.ne'
  by_cases zero : p.derivative.eval z = 0
  · simp only [zero, norm_zero, mul_zero, sub_zero, zero_add, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (boundary p hz) dp.le
  rw [add_comm]; apply radial (norm_pos_iff.mpr zero); intro w hw
  let f := p - C (w / d)
  have deg : f.natDegree = p.natDegree := natDegree_sub_C
  have big : ‖p.toAddCircle‖ < ‖w / d‖ := by
    rw [norm_div, lt_div_iff₀ (norm_pos_iff.mpr dn)]; simpa [d, mul_comm] using hw
  have out (r : ℂ) (root : r ∈ f.roots) : 1 ≤ ‖r‖ := by
    by_contra! hin
    have er : p.eval r = w / d := sub_eq_zero.mp (by
      simpa [f] using (isRoot_of_mem_roots root).eq_zero)
    exact big.not_ge (er ▸ disk_bound p hin.le)
  have cmp := compare f (deg ▸ hd) 1 le_rfl out z hz
  simp only [f, derivative_sub, derivative_C, sub_zero, eval_sub, eval_C, natDegree_sub_C,
    one_mul] at cmp
  have eq : d * (p.eval z - w / d) - z * p.derivative.eval z =
      d * p.eval z - z * p.derivative.eval z - w := by field_simp [dn]; ring
  change _ ≤ ‖d * (p.eval z - w / d) - z * p.derivative.eval z‖ at cmp
  rwa [eq] at cmp

end Malik

open Malik in
/-- **Malik's sharp refinement of the Erdős–Lax inequality.** If every zero of a complex
polynomial $p$ of degree $d$ has modulus at least $\rho\ge1$, then its derivative's maximum
modulus on the unit circle is at most $d/(1+\rho)$ times that of $p$. For $\rho=1$ this gives
the Erdős–Lax bound; for a constant polynomial both sides are zero.

Source: H. Queffélec and R. Zarouf, *On Bernstein's inequality for polynomials*, Anal. Math. Phys.
9 (2019), no. 3, 1181–1207, [DOI](https://doi.org/10.1007/s13324-019-00294-x), read in
[arXiv:1903.10801v1](https://arxiv.org/pdf/1903.10801v1), §3, Theorem 3.5, pp. 10–11, which
attributes the refinement of Lax's bound to Malik [17] (not read). -/
theorem malik_erdos_lax (p : ℂ[X]) {ρ : ℝ} (hr : 1 ≤ ρ) (outside : ∀ w ∈ p.roots, ρ ≤ ‖w‖) :
    ‖p.derivative.toAddCircle‖ ≤ (p.natDegree : ℝ) / (1 + ρ) * ‖p.toAddCircle‖ := by
  by_cases zero : p.natDegree = 0
  · simp [zero, derivative_of_natDegree_zero zero]
  have hd := Nat.pos_of_ne_zero zero
  apply (ContinuousMap.norm_le _ (by positivity)).mpr; intro x
  let z : ℂ := x.toCircle
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  rw [eval_circle]; change ‖p.derivative.eval z‖ ≤ _
  have a := compare p hd ρ hr outside z hz; have b := circle_sum p hd z hz
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith

open Malik in
/-- **Sharpness of Malik's circle derivative bound.** For $p=(X+\rho)^n$ with $\rho\ge1$ and
$n\ge1$, all roots have modulus $\rho$, and the unit-circle maxima of $p$ and $p'$ yield equality.
Both maxima occur at $1$.

Source: H. Queffélec and R. Zarouf, *On Bernstein's inequality for polynomials*, Anal. Math. Phys.
9 (2019), no. 3, 1181–1207, [DOI](https://doi.org/10.1007/s13324-019-00294-x), read in
[arXiv:1903.10801v1](https://arxiv.org/pdf/1903.10801v1), §3, Theorem 3.5 and its proof,
pp. 10–11, for the optimal constant and the normalized extremizer $((z+\rho)/(1+\rho))^n$.
The polynomial here is its nonzero scalar multiple. -/
theorem malik_erdos_lax_sharp (n : ℕ) (hn : 0 < n) {ρ : ℝ} (hr : 1 ≤ ρ) :
    let p : ℂ[X] := (X + C (ρ : ℂ)) ^ n
    p.natDegree = n ∧ (∀ w ∈ p.roots, ‖w‖ = ρ) ∧ ‖p.toAddCircle‖ = (1 + ρ) ^ n ∧
      ‖p.derivative.toAddCircle‖ = (n : ℝ) / (1 + ρ) * ‖p.toAddCircle‖ := by
  let p : ℂ[X] := (X + C (ρ : ℂ)) ^ n
  have rp : 0 < ρ := zero_lt_one.trans_le hr
  have deg : p.natDegree = n := by simp [p, natDegree_pow]
  have roots (w : ℂ) (hw : w ∈ p.roots) : ‖w‖ = ρ := by
    rw [show p = _ from rfl, roots_pow, roots_X_add_C] at hw
    have ew : w = -(ρ : ℂ) := by simpa [hn.ne'] using hw
    rw [ew, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos rp]
  have mx : ‖p.toAddCircle‖ = (1 + ρ) ^ n := by
    apply le_antisymm
    · apply (ContinuousMap.norm_le _ (by positivity)).mpr; intro x
      rw [eval_circle]; simp only [p, eval_pow, eval_add, eval_X, eval_C, norm_pow]
      apply pow_le_pow_left₀ (norm_nonneg _) _
      simpa [abs_of_pos rp] using norm_add_le (x.toCircle : ℂ) (ρ : ℂ)
    · have v := boundary p (norm_one (α := ℂ))
      simpa [p, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_pow,
        abs_of_pos (show 0 < 1 + ρ by linarith)] using v
  refine ⟨deg, roots, mx, le_antisymm ?_ ?_⟩
  · have e := malik_erdos_lax p hr (fun w hw ↦ (roots w hw).ge)
    rwa [deg] at e
  · have de : p.derivative.eval 1 = (n : ℂ) * ((1 + ρ : ℝ) : ℂ) ^ (n - 1) := by
      simp [p, derivative_pow]
    have e := boundary p.derivative (norm_one (α := ℂ)); rw [de, norm_mul, norm_pow] at e
    have pos : 0 < 1 + ρ := by linarith
    rw [Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos] at e
    have factor : (1 + ρ) ^ n = (1 + ρ) ^ (n - 1) * (1 + ρ) := by
      conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
    change (n : ℝ) / (1 + ρ) * ‖p.toAddCircle‖ ≤ ‖p.derivative.toAddCircle‖
    rw [mx, factor]; convert e using 1; field_simp [pos.ne']

end Polynomial
