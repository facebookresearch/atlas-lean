/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private noncomputable def pairScore (r a b c d : ℝ) := ((1+r)*(a*c+b*d)+(1-r)*(a*d+b*c))/4
private lemma sort_diff (r a b c d : ℝ) :
    pairScore r (min a b) (max a b) (min c d) (max c d) - pairScore r a b c d =
      r*(|(b-a)*(d-c)|-(b-a)*(d-c))/4 := by
  rw [abs_mul]; rcases le_total a b with h|h <;> rcases le_total c d with k|k
  · rw [min_eq_left h,max_eq_right h,min_eq_left k,max_eq_right k,
      abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr k)]; ring
  · rw [min_eq_left h,max_eq_right h,min_eq_right k,max_eq_left k,
      abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr k)]; unfold pairScore; ring
  · rw [min_eq_right h,max_eq_left h,min_eq_left k,max_eq_right k,
      abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonneg (sub_nonneg.mpr k)]; unfold pairScore; ring
  · rw [min_eq_right h,max_eq_left h,min_eq_right k,max_eq_left k,
      abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr k)]; unfold pairScore; ring

/-- **Noise kernel on the cube.** For a real `r` and `x y : BoolCube n`,
`splitNoiseKernel r x y = ∏ i, (1 + r * cubeVal (x i) * cubeVal (y i)) / 2`: each factor is
$(1+r)/2$ when `x i = y i` and $(1-r)/2$ otherwise. -/
noncomputable def splitNoiseKernel {n : ℕ} (r : ℝ) (x y : BoolCube n) : ℝ :=
  ∏ i, (1 + r * cubeVal (x i) * cubeVal (y i)) / 2

/-- **Noise stability with one distinguished bit.** For a real `r` and
`g : Bool → BoolCube n → ℝ`, `splitNoiseStab r g` is the average over `x` of the sum over `y`
of `splitNoiseKernel r x y` times
`((1 + r) * (g false x * g false y + g true x * g true y) +
(1 - r) * (g false x * g true y + g true x * g false y)) / 4`.
It equals `boolNoiseStab r` of the function `z ↦ g (z 0) (Fin.tail z)` on `n + 1` bits
(`splitNoiseStab_eq_boolNoiseStab`). -/
noncomputable def splitNoiseStab {n : ℕ} (r : ℝ) (g : Bool → BoolCube n → ℝ) : ℝ :=
  𝔼 x, ∑ y, splitNoiseKernel r x y *
    (((1 + r) * (g false x * g false y + g true x * g true y) +
      (1 - r) * (g false x * g true y + g true x * g false y)) / 4)

/-- **Sorting one bit.** For `f : Bool → BoolCube n → ℝ`, `polarize f true x` is the larger and
`polarize f false x` the smaller of `f false x` and `f true x`. -/
noncomputable def polarize {n : ℕ} (f : Bool → BoolCube n → ℝ) : Bool → BoolCube n → ℝ :=
  fun b x => if b then max (f false x) (f true x) else min (f false x) (f true x)

private lemma sum_cube_succ {n : ℕ} (G : BoolCube (n + 1) → ℝ) :
    ∑ z, G z = ∑ x : BoolCube n, (G (Fin.cons true x) + G (Fin.cons false x)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← sum_add_distrib]
  rfl

/-- **The split form is the library's noise stability.** For a real `r` and
`f : Bool → BoolCube n → ℝ`, `splitNoiseStab r f = boolNoiseStab r F`, where
`F : BoolCube (n + 1) → ℝ` is `F z = f (z 0) (Fin.tail z)`. -/
theorem splitNoiseStab_eq_boolNoiseStab {n : ℕ} (r : ℝ) (f : Bool → BoolCube n → ℝ) :
    splitNoiseStab r f = boolNoiseStab r (fun z : BoolCube (n + 1) => f (z 0) (Fin.tail z)) := by
  classical
  simp only [splitNoiseStab, boolNoiseStab, boolNoiseOp, Fintype.expect_eq_sum_div_card]
  rw [sum_cube_succ]
  simp only [sum_cube_succ (n := n) (fun y => _ * f (y 0) (Fin.tail y)), Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Fin.tail_cons, cubeVal_true, cubeVal_false,
    splitNoiseKernel.eq_1]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [pow_succ', ← div_div]
  congr 1
  rw [sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun y _ => ?_
  ring

/-- **Exact gain from sorting one bit in a two-query noise test.**
Let a real response depend on a distinguished bit and $n$ other fair bits. Form a second
input by independently keeping each bit with probability $(1+r)/2$ and flipping it otherwise,
with $0<r<1$. Noise stability (`splitNoiseStab`, equal to the library's `boolNoiseStab` of the
response on $n+1$ bits) is the expected product of the two responses. Sort the two values over
the distinguished bit on each fiber, putting the larger at true. If $d(x)$ is the true
minus false response on fiber $x$, sorting gains exactly $r/4$ times the noisy-pair
mean of $|d(x)d(y)|-d(x)d(y)$. Stability is unchanged precisely when all differences
are nonnegative or all are nonpositive.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, Exercise 2.52(c), p. 65, and the noise-stability definition in §2.4. The
exercise asks for monotonicity of stability under coordinate sorting. The exact gain identity
and its equality criterion for real responses are proved here. -/
theorem polarization_noise_gain {n : ℕ} (r : ℝ) (hr : r ∈ Set.Ioo 0 1)
    (f : Bool → BoolCube n → ℝ) :
    let d := fun x => f true x - f false x
    splitNoiseStab r (polarize f) - splitNoiseStab r f =
        r/4 * (𝔼 x, ∑ y, splitNoiseKernel r x y*(|d x*d y|-d x*d y)) ∧
      splitNoiseStab r f ≤ splitNoiseStab r (polarize f) ∧
      (splitNoiseStab r (polarize f) = splitNoiseStab r f ↔ (∀ x,0≤d x) ∨ (∀ x,d x≤0)) := by
  classical
  intro d
  let w := splitNoiseKernel (n := n) r
  let stab := splitNoiseStab (n := n) r
  let g := polarize f
  change stab g-stab f = r/4 * (𝔼 x, ∑ y,w x y*(|d x*d y|-d x*d y)) ∧
      stab f ≤ stab g ∧ (stab g=stab f ↔ (∀ x,0≤d x) ∨ (∀ x,d x≤0))
  have wp x y : 0<w x y := prod_pos fun i _ => by
    cases u : x i <;> cases v : y i <;> simp [cubeVal] <;> linarith [hr.1,hr.2]
  let h x y := w x y*(|d x*d y|-d x*d y)
  have nn x y : 0≤h x y := mul_nonneg (wp x y).le (sub_nonneg.mpr (le_abs_self _))
  have eq : stab g-stab f = r/4 * (𝔼 x,∑ y,h x y) := by
    dsimp only [stab, splitNoiseStab]; rw [← expect_sub_distrib,mul_expect]
    apply expect_congr rfl; intro x _
    rw [← sum_sub_distrib,mul_sum]; apply sum_congr rfl; intro y _
    have H := sort_diff r (f false x) (f true x) (f false y) (f true y)
    change w x y * pairScore r (min _ _) (max _ _) (min _ _) (max _ _) -
      w x y * pairScore r (f false x) (f true x) (f false y) (f true y) = r/4*h x y
    dsimp only [h,d]
    linear_combination w x y*H
  have nz : 0≤𝔼 x,∑ y,h x y := expect_nonneg fun x _ => sum_nonneg fun y _ => nn x y
  refine ⟨eq,by nlinarith [mul_nonneg hr.1.le nz],?_⟩
  constructor
  · intro same
    have z : (𝔼 x,∑ y,h x y)=0 := by
      rw [same,sub_self] at eq
      exact (mul_eq_zero.mp eq.symm).resolve_left (div_ne_zero hr.1.ne' (by norm_num))
    have pairs x y : 0≤d x*d y := by
      have s := (expect_eq_zero_iff_of_nonneg (s := univ) (fun x _ =>
        sum_nonneg (fun y _ => nn x y))).mp z x (mem_univ _)
      have p := (sum_eq_zero_iff_of_nonneg (fun y _ => nn x y)).mp s y (mem_univ _)
      exact abs_eq_self.mp (sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left (wp x y).ne'))
    by_cases all : ∀ x,d x≤0
    · exact Or.inr all
    · push Not at all; obtain ⟨x,hx⟩ := all
      exact Or.inl fun y => nonneg_of_mul_nonneg_right (pairs x y) hx
  · intro same
    have z x y : h x y=0 := by
      have p : 0≤d x*d y := same.elim (fun h => mul_nonneg (h _) (h _))
        (fun h => mul_nonneg_of_nonpos_of_nonpos (h _) (h _))
      simp only [h,abs_of_nonneg p,sub_self,mul_zero]
    exact sub_eq_zero.mp (by simpa [z] using eq)

end BooleanCube
