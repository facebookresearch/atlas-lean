/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.QuaternionPower.Homogenize
import Mathlib.Tactic

/-!
# Zeros of two-sided quaternionic polynomial functions
-/

public noncomputable section
open CategoryTheory Metric NormedSpace
open scoped Quaternion
namespace AlgebraicTopology.QuaternionPower
local macro "S" : term => `(TopCat.sphere.{0} 3)
local notation "U" => sphere (0 : ℍ) 1
variable (n : ℕ) (a b : ℕ → ℍ) (c : ℍ)

private def direction (x : ℍ) (hx : x ≠ 0) : U :=
  ⟨normalize x, mem_sphere_zero_iff_norm.mpr (norm_normalize hx)⟩

private def slide (v : unitInterval × S) :=
  homogeneous n a b c v.1 ((1 - (v.1 : ℝ)) • (chart v.2 : ℍ))

private lemma slide_cont : Continuous (slide n a b c) := by
  have hq : Continuous (fun v : unitInterval × S => (chart v.2 : ℍ)) :=
    continuous_subtype_val.comp (chart.continuous.comp continuous_snd)
  unfold slide homogeneous; fun_prop

private def contraction (hn : 0 < n) (h : ∀ x, monic n a b c x ≠ 0) :
    TopCat.Homotopy (power (n : ℤ)) (TopCat.ofHom (ContinuousMap.const S
      (chart.symm (direction (monic n a b c 0) (h 0))))) where
  toFun v := chart.symm (direction (slide n a b c v) (nonzero_slice n a b c hn h v.1 (chart v.2)))
  continuous_toFun := by
    apply chart.symm.continuous.comp; apply Continuous.subtype_mk
    change Continuous fun v => ‖slide n a b c v‖⁻¹ • slide n a b c v
    exact ((slide_cont n a b c).norm.inv₀ fun v => norm_ne_zero_iff.mpr
      (nonzero_slice n a b c hn h v.1 (chart v.2))).smul (slide_cont ..)
  map_zero_left x := by
    apply congrArg chart.symm; apply Subtype.ext
    change normalize (homogeneous n a b c 0 ((1-(0 : ℝ)) • (chart x : ℍ))) = ((chart x : ℍ)^(n : ℤ))
    rw [at_zero n a b c hn, sub_zero, one_smul, zpow_natCast, normalize_eq_self_of_norm_eq_one]
    simp [norm_pow, mem_sphere_zero_iff_norm.mp (chart x).property]
  map_one_left x := by
    apply congrArg chart.symm; apply Subtype.ext
    change normalize (homogeneous n a b c 1 ((1-(1 : ℝ)) • (chart x : ℍ))) =
      normalize (monic n a b c 0)
    rw [sub_self, zero_smul, at_one]

lemma monic_root (hn : 0 < n) : ∃ x, monic n a b c x = 0 := by
  by_contra! h
  exact not_null n (by exact_mod_cast hn.ne') _ ⟨contraction n a b c hn h⟩

-- Coefficients are kept on their designated sides, including the leading ones.
@[expose] def evaluate (L R : ℍ) (x : ℍ) :=
  L * x^n * R + (∑ j ∈ Finset.range n, a j * x^j * b j) + c

/-- **Every positive-degree two-sided quaternionic polynomial takes every quaternionic value.**
Let $L,R$ be nonzero real quaternions and $n>0$. For arbitrary quaternionic coefficients on
both sides of each lower power, $x\mapsto Lx^nR+\sum_{j<n}a_jx^jb_j+c$ is surjective on
$\mathbb H$. In particular it has a quaternionic zero. No coefficients need commute.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 10(c), printed p. 292, for existence of a root. Surjectivity is derived here. -/
theorem surjective (hn : 0 < n) (L R : ℍ) (hL : L ≠ 0) (hR : R ≠ 0) :
    Function.Surjective (evaluate n a b c L R) := by
  intro y
  obtain ⟨x, hx⟩ := monic_root n (fun j => L⁻¹ * a j) (fun j => b j * R⁻¹)
    (L⁻¹ * (c-y) * R⁻¹) hn
  refine ⟨x, ?_⟩
  have eq := congrArg (fun z => L * z * R) hx
  simp only [monic, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_zero, zero_mul] at eq
  simp only [← mul_assoc, mul_inv_cancel₀ hL, one_mul, inv_mul_cancel_right₀ hR] at eq
  unfold evaluate; apply sub_eq_zero.mp; rwa [add_sub_assoc]

lemma exists_zero (hn : 0 < n) (L R : ℍ) (hL : L ≠ 0) (hR : R ≠ 0) :
    ∃ x, evaluate n a b c L R x = 0 := surjective n a b c hn L R hL hR 0

end AlgebraicTopology.QuaternionPower
