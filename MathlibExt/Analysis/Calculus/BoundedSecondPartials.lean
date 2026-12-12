/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Calculus.ContinuousPartialsContDiff
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Bounded second coordinate partials

Existence of all ordered second partials with separate uniform bounds gives a continuously
differentiable planar function. The differential is globally Lipschitz, and the first-order
Taylor error admits a quadratic bound that keeps the individual coordinate bounds.
-/

public section

open Set Filter Metric
open scoped NNReal Topology ContDiff

namespace BoundedSecondPartials

local notation "Plane" => (Fin 2 → ℝ)
private abbrev e (i : Fin 2) : Plane := Pi.single i 1

private theorem axis_step {g D : Plane → ℝ} {j : Fin 2} {M : ℝ≥0}
    (hd : ∀ x, HasLineDerivAt ℝ g (D x) x (e j)) (hb : ∀ x, |D x| ≤ M) (x : Plane) (t : ℝ) :
    |g (x + t • e j) - g x| ≤ M * |t| := by
  have h (s : ℝ) : HasDerivAt (fun r : ℝ => g (x + r • e j)) (D (x + s • e j)) s := by
    have hs : HasDerivAt (fun r : ℝ => g (x + s • e j + (r - s) • e j)) (D (x + s • e j)) s :=
      HasDerivAt.comp_sub_const s s (by simpa [HasLineDerivAt] using hd (x + s • e j))
    convert hs using 2 with r
    congr 1; rw [sub_smul]; abel
  have H := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s (_ : s ∈ (univ : Set ℝ)) => (h s).hasDerivWithinAt)
    (fun s _ => hb (x + s • e j)) (mem_univ (0 : ℝ)) (mem_univ t)
  simpa [Real.norm_eq_abs] using H

variable {f : Plane → ℝ} {g : Fin 2 → Plane → ℝ} {H : Fin 2 → Fin 2 → Plane → ℝ}
  {M : Fin 2 → Fin 2 → ℝ≥0}

private theorem row_bound (h₂ : ∀ i j x, HasLineDerivAt ℝ (g i) (H i j x) x (e j))
    (hb : ∀ i j x, |H i j x| ≤ M i j) (i : Fin 2) (x y : Plane) :
    |g i y - g i x| ≤ ∑ j, (M i j : ℝ) * |y j - x j| := by
  let z := x + (y 0 - x 0) • e 0
  have hy : z + (y 1 - x 1) • e 1 = y := by
    funext j; fin_cases j <;> simp [z, e, smul_eq_mul]
  have h₀ := axis_step (j := 0) (M := M i 0) (h₂ i 0) (hb i 0) x (y 0 - x 0)
  have h₁ := axis_step (j := 1) (M := M i 1) (h₂ i 1) (hb i 1) z (y 1 - x 1)
  rw [hy] at h₁
  calc
    |g i y - g i x| ≤ |g i y - g i z| + |g i z - g i x| := abs_sub_le _ _ _
    _ ≤ M i 1 * |y 1 - x 1| + M i 0 * |y 0 - x 0| := add_le_add h₁ h₀
    _ = _ := by rw [Fin.sum_univ_two, add_comm]

private theorem row_lipschitz (h₂ : ∀ i j x, HasLineDerivAt ℝ (g i) (H i j x) x (e j))
    (hb : ∀ i j x, |H i j x| ≤ M i j) (i : Fin 2) : LipschitzWith (∑ j, M i j) (g i) := by
  apply LipschitzWith.of_dist_le_mul; intro y x
  rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_sum, Finset.sum_mul]
  exact (row_bound h₂ hb i x y).trans (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (norm_le_pi_norm (y - x) j) (M i j).coe_nonneg)

private theorem differential
    (h₁ : ∀ i x, HasLineDerivAt ℝ f (g i x) x (e i))
    (h₂ : ∀ i j x, HasLineDerivAt ℝ (g i) (H i j x) x (e j))
    (hb : ∀ i j x, |H i j x| ≤ M i j) (x : Plane) :
    HasFDerivAt f (∑ i, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (g i x)) x :=
  MetaMathlibExt.hasFDerivAt_of_hasLineDerivAt_single (.of_forall fun y i => h₁ i y)
    (fun i => (row_lipschitz h₂ hb i).continuous.continuousAt)

/-- **Bounded second coordinate partials imply continuous differentiability in the plane.**
Let $f:\mathbb R^2\to\mathbb R$ have both first partials everywhere. Suppose each first partial
has both coordinate partials everywhere, and each of the four resulting functions is bounded
in absolute value. Then $f$ is $C^1$. Continuity of the second partials is not assumed.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.6, Exercise 8.6.6, p. 63. -/
theorem contDiff_of_bounded_second_partials {f : (Fin 2 → ℝ) → ℝ}
    (h₁ : ∀ i x, LineDifferentiableAt ℝ f x (Pi.single i 1))
    (h₂ : ∀ i j x, LineDifferentiableAt ℝ (fun p => lineDeriv ℝ f p (Pi.single i 1)) x
      (Pi.single j 1))
    (hb : ∀ i j, ∃ C : ℝ≥0, ∀ x, |lineDeriv ℝ (fun p => lineDeriv ℝ f p (Pi.single i 1)) x
      (Pi.single j 1)| ≤ C) : ContDiff ℝ 1 f := by
  choose M hM using hb
  apply contDiffOn_univ.mp
  apply (MetaMathlibExt.contDiffOn_one_iff_lineDeriv_single isOpen_univ).mpr
  intro i
  exact ⟨fun x _ => h₁ i x,
    (row_lipschitz (fun k j x => (h₂ k j x).hasLineDerivAt) hM i).continuous.continuousOn⟩

/-- **Lipschitz bound for the differential from bounded second partials.**
In the real plane with the maximum norm, suppose $g_i=\partial_i f$ exists everywhere and
$H_{ij}=\partial_j g_i$ exists everywhere with $|H_{ij}|\le M_{ij}$ for nonnegative constants
$M_{ij}$. The Fréchet differential of $f$ is globally Lipschitz in operator norm with constant
$\sum_{i,j} M_{ij}$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.6, Exercise
8.6.6, p. 63, asks only for continuous differentiability. The global Lipschitz estimate and its
constant are derived here. -/
theorem lipschitz_fderiv (h₁ : ∀ i x, HasLineDerivAt ℝ f (g i x) x (Pi.single i 1))
    (h₂ : ∀ i j x, HasLineDerivAt ℝ (g i) (H i j x) x (Pi.single j 1))
    (hb : ∀ i j x, |H i j x| ≤ M i j) : LipschitzWith (∑ i, ∑ j, M i j) (fderiv ℝ f) := by
  apply LipschitzWith.of_dist_le_mul; intro y x
  rw [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity); intro v
  have form (z : Plane) : fderiv ℝ f z v = ∑ i, v i * g i z := by
    rw [(differential h₁ h₂ hb z).fderiv]; simp [smul_eq_mul]
  rw [sub_apply, form, form, ← Finset.sum_sub_distrib, Real.norm_eq_abs]
  simp_rw [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [NNReal.coe_sum, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum; intro i _
  rw [abs_mul, mul_comm, mul_assoc]
  have hgi := (row_lipschitz h₂ hb i).dist_le_mul y x
  rw [Real.dist_eq] at hgi
  exact (mul_le_mul_of_nonneg_right hgi (abs_nonneg _)).trans
    (by rw [← mul_assoc]; gcongr; exact norm_le_pi_norm v i)

/-- **A quadratic linearization error with individual second-partial bounds.**
For a real planar function $f$, suppose $g_i=\partial_i f$ and $H_{ij}=\partial_j g_i$ exist
everywhere, with $|H_{ij}|\le M_{ij}$ everywhere. For any displacement $v$ from $x$, the absolute
error in the linear approximation is at most $\tfrac12\sum_{i,j} M_{ij}|v_i||v_j|$. No joint
differentiability of the first partials is assumed.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.6, Exercise
8.6.6, p. 63, poses the $C^1$ regularity problem. The quadratic error bound, its factor $1/2$
and its entrywise weights are derived here. -/
theorem abs_linearization_error (h₁ : ∀ i x, HasLineDerivAt ℝ f (g i x) x (Pi.single i 1))
    (h₂ : ∀ i j x, HasLineDerivAt ℝ (g i) (H i j x) x (Pi.single j 1))
    (hb : ∀ i j x, |H i j x| ≤ M i j) (x v : Fin 2 → ℝ) :
    |f (x + v) - f x - fderiv ℝ f x v| ≤ (∑ i, ∑ j, (M i j : ℝ) * |v j| * |v i|) / 2 := by
  let L (z : Plane) := fderiv ℝ f z v
  let K := ∑ i, ∑ j, (M i j : ℝ) * |v j| * |v i|
  have hL (z : Plane) : L z = ∑ i, v i * g i z := by
    dsimp [L]; rw [(differential h₁ h₂ hb z).fderiv]; simp [smul_eq_mul]
  let R (t : ℝ) := f (x + t • v) - f x - t * L x
  have hR (t : ℝ) : HasDerivAt R (L (x + t • v) - L x) t := by
    have hpath : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    have hline := (differential h₁ h₂ hb (x + t • v)).differentiableAt.hasFDerivAt.comp_hasDerivAt
      t hpath
    simpa [R, L, Function.comp_def] using
      (hline.sub_const (f x)).fun_sub ((hasDerivAt_id' t).mul_const (L x))
  have hbound (t : ℝ) (ht : 0 ≤ t) : |L (x + t • v) - L x| ≤ t * K := by
    rw [hL, hL, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold K; rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i _
    have h := row_bound h₂ hb i x (x + t • v)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
      abs_of_nonneg ht] at h
    calc |v i * (g i (x + t • v) - g i x)| ≤ |v i| * (∑ j, (M i j : ℝ) * (t * |v j|)) := by
           rw [abs_mul]; gcongr
         _ = t * ∑ j, (M i j : ℝ) * |v j| * |v i| := by
           simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  have hQ (t : ℝ) : HasDerivAt (fun s : ℝ => K / 2 * s ^ 2) (t * K) t := by
    convert (hasDerivAt_pow 2 t).const_mul (K / 2) using 1; push_cast; ring
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (f := R) (B := fun s => K / 2 * s ^ 2) (fun s _ => (hR s).continuousAt.continuousWithinAt)
    (fun s _ => (hR s).hasDerivWithinAt) (by simp [R]) hQ (fun t ht => hbound t ht.1)
    (x := 1) (by norm_num)
  simpa [R, L, K, Real.norm_eq_abs] using h

end BoundedSecondPartials
