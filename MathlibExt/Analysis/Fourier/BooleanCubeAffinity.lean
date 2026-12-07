/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Affinity testing on the Boolean cube

In the sign encoding, the affine functions are the signed Fourier characters. The test draws
three independent uniform points `x, y, z` and also queries `(x y) z`, which is uniform by
translation invariance. Its acceptance probability is controlled by the fourth Fourier moment.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014
  ([arXiv:2105.10386](https://arxiv.org/abs/2105.10386)), Exercise 1.29(a–c).
-/

@[expose] public section

namespace BooleanCube

open scoped BigOperators

variable {n : ℕ}

/-- **Acceptance probability of the four-query affinity test.** For a sign-valued function `f`
on the Boolean cube, average over uniform independent `x`, `y`, and `z`. The test accepts if
`f x * f y * f z = f (cubeMul (cubeMul x y) z)`, the sign encoding of the affine identity in
R. O'Donnell, *Analysis of Boolean Functions*, Exercise 1.29(a–c). -/
noncomputable def affinityAcceptProb (f : BoolCube n → ℝ) : ℝ :=
  𝔼 x, 𝔼 y, 𝔼 z, if f x * f y * f z = f (cubeMul (cubeMul x y) z) then (1 : ℝ) else 0

/-- **Four-point Fourier identity.** For a real-valued function on the Boolean cube, the mean of
`f(x) f(y) f(z) f((x y) z)` over independent uniform `x, y, z` is `∑ S, f̂(S)^4`
(O'Donnell, *Analysis of Boolean Functions*, Exercise 1.29(b)). -/
theorem expect_four_mul_eq_sum_boolFourierCoeff_fourth (f : BoolCube n → ℝ) :
    (𝔼 x, 𝔼 y, 𝔼 z, f x * f y * f z * f (cubeMul (cubeMul x y) z)) =
      ∑ S, boolFourierCoeff n f S ^ 4 := by
  calc
    _ = 𝔼 x, 𝔼 y, f x * f y * boolConv f f (cubeMul x y) := by
      simp only [boolConv, Finset.mul_expect, mul_assoc]
    -- For fixed `x`, write `u = x y`; translation by `x` preserves the uniform mean.
    _ = 𝔼 x, 𝔼 u, f x * f (cubeMul u x) * boolConv f f u := by
      refine Finset.expect_congr rfl fun x _ => ?_
      have h := expect_comp_cubeMul (fun u => f x * f (cubeMul u x) * boolConv f f u) x
      simp only [cubeMul_cubeMul_self] at h
      simpa only [cubeMul_comm x] using h
    _ = 𝔼 u, boolConv f f u ^ 2 := by
      rw [Finset.expect_comm]
      simp only [sq, boolConv, Finset.expect_mul]
    _ = _ := by
      rw [expect_sq_eq_sum_boolFourierCoeff_sq]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [boolFourierCoeff_boolConv]
      ring

private theorem affinity_identity_iff {f : BoolCube n → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    (∀ x y z, f x * f y * f z = f (cubeMul (cubeMul x y) z)) ↔
      ∃ (S : Finset (Fin n)) (s : ℝ), (s = 1 ∨ s = -1) ∧ f = fun x => s * cubeChi n S x := by
  constructor
  · intro h
    let e : BoolCube n := fun _ => true
    have he (x : BoolCube n) : cubeMul x e = x := by
      funext i
      simp only [cubeMul, e]
      cases x i <;> rfl
    let g : BoolCube n → ℝ := fun x => f e * f x
    have hg (x : BoolCube n) : g x = 1 ∨ g x = -1 := by
      rcases hf e with hs | hs <;> rcases hf x with hx | hx <;> simp [g, hs, hx]
    have hs : f e * f e = 1 := mul_self_eq_one_iff.mpr (hf e)
    have hmul (x y : BoolCube n) : g x * g y = g (cubeMul x y) := by
      have hxy := h x y e
      rw [he] at hxy
      calc
        g x * g y = f e * (f x * f y * f e) := by dsimp [g]; ring
        _ = g (cubeMul x y) := by dsimp [g]; rw [hxy]
    obtain ⟨S, hS⟩ := blr_test hg (ε := 0) (by simp [blrAcceptProb, hmul])
    have hind (x : BoolCube n) : 0 ≤ (if g x ≠ cubeChi n S x then (1 : ℝ) else 0) := by
      split <;> norm_num
    have hdist : boolDist g (cubeChi n S) = 0 :=
      hS.antisymm (Finset.expect_nonneg fun x _ => hind x)
    refine ⟨S, f e, hf e, funext fun x => ?_⟩
    have hzero := (Finset.expect_eq_zero_iff_of_nonneg (fun x _ => hind x)).mp hdist
      x (Finset.mem_univ x)
    have hx : g x = cubeChi n S x := by
      by_contra hne
      simp [hne] at hzero
    calc
      f x = (f e * f e) * f x := by rw [hs, one_mul]
      _ = f e * g x := by dsimp [g]; ring
      _ = f e * cubeChi n S x := by rw [hx]
  · rintro ⟨S, s, hs, rfl⟩ x y z
    simp only [cubeChi_cubeMul]
    calc
      _ = (s * s) * (s * (cubeChi n S x * cubeChi n S y * cubeChi n S z)) := by ring
      _ = _ := by rw [mul_self_eq_one_iff.mpr hs, one_mul]

private theorem affinityAcceptProb_eq {f : BoolCube n → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) :
    affinityAcceptProb f = 1 / 2 + 1 / 2 * ∑ S, boolFourierCoeff n f S ^ 4 := by
  have hind (x y z : BoolCube n) :
      (if f x * f y * f z = f (cubeMul (cubeMul x y) z) then (1 : ℝ) else 0) =
        1 / 2 + 1 / 2 * (f x * f y * f z * f (cubeMul (cubeMul x y) z)) := by
    rcases hf x with hx | hx <;> rcases hf y with hy | hy <;> rcases hf z with hz | hz <;>
      rcases hf (cubeMul (cubeMul x y) z) with hw | hw <;> norm_num [hx, hy, hz, hw]
  simp_rw [affinityAcceptProb, hind, Finset.expect_add_distrib, Fintype.expect_const,
    ← Finset.mul_expect, expect_four_mul_eq_sum_boolFourierCoeff_fourth]

private theorem boolDist_mul_cubeChi {f : BoolCube n → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1)
    (S : Finset (Fin n)) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    boolDist f (fun x => s * cubeChi n S x) = 1 / 2 - 1 / 2 * (s * boolFourierCoeff n f S) := by
  let g : BoolCube n → ℝ := fun x => s * f x
  have hg (x : BoolCube n) : g x = 1 ∨ g x = -1 := by
    rcases hs with hs | hs <;> rcases hf x with hx | hx <;> simp [g, hs, hx]
  have hd : boolDist f (fun x => s * cubeChi n S x) = boolDist g (cubeChi n S) := by
    refine Finset.expect_congr rfl fun x _ => ?_
    rcases hs with rfl | rfl
    · simp [g]
    · have h : f x = -1 * cubeChi n S x ↔ -1 * f x = cubeChi n S x := by
        simp only [neg_one_mul]
        exact neg_eq_iff_eq_neg.symm
      simp only [g, ne_eq, h]
  rw [hd, boolDist_cubeChi_eq hg]
  simp only [boolFourierCoeff_eq_expect, g, mul_assoc, Finset.mul_expect]

private theorem affinity_soundness {f : BoolCube n → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1)
    {ε : ℝ} (hacc : 1 - ε ≤ affinityAcceptProb f) :
    ∃ (S : Finset (Fin n)) (s : ℝ), (s = 1 ∨ s = -1) ∧
      boolDist f (fun x => s * cubeChi n S x) ≤ ε := by
  let a := boolFourierCoeff n f
  obtain ⟨S, -, hS⟩ := Finset.exists_max_image Finset.univ (fun T => |a T|) Finset.univ_nonempty
  have hsq : ∑ T, a T ^ 2 = 1 := by
    rw [← expect_sq_eq_sum_boolFourierCoeff_sq]
    have h1 : ∀ x, f x ^ 2 = 1 := fun x => by rcases hf x with h | h <;> simp [h]
    simp [h1]
  have hSsq : a S ^ 2 ≤ 1 := by
    rw [← hsq]
    exact Finset.single_le_sum (f := fun T => a T ^ 2) (fun T _ => sq_nonneg (a T))
      (Finset.mem_univ S)
  have habs : |a S| ≤ 1 := by
    rw [← sq_abs] at hSsq
    nlinarith [abs_nonneg (a S)]
  have hfourth : ∑ T, a T ^ 4 ≤ |a S| := by
    calc
      _ = ∑ T, a T ^ 2 * a T ^ 2 := Finset.sum_congr rfl fun T _ => by ring
      _ ≤ ∑ T, |a S| * a T ^ 2 := by
        refine Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_right ?_ (sq_nonneg (a T))
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hS T hT) 2).trans
          (by simpa only [pow_two, mul_one] using
            mul_le_mul_of_nonneg_left habs (abs_nonneg (a S)))
      _ = _ := by rw [← Finset.mul_sum, hsq, mul_one]
  rw [affinityAcceptProb_eq hf] at hacc
  change 1 - ε ≤ 1 / 2 + 1 / 2 * ∑ T, a T ^ 4 at hacc
  have hdist : 1 / 2 - 1 / 2 * |a S| ≤ ε := by linarith
  by_cases h : 0 ≤ a S
  · refine ⟨S, 1, Or.inl rfl, ?_⟩
    rw [boolDist_mul_cubeChi hf S (Or.inl rfl), one_mul]
    simpa only [abs_of_nonneg h] using hdist
  · refine ⟨S, -1, Or.inr rfl, ?_⟩
    rw [boolDist_mul_cubeChi hf S (Or.inr rfl), neg_one_mul]
    simpa only [abs_of_neg (lt_of_not_ge h)] using hdist

/-- **Four-query affinity test.** For a sign-valued function on the Boolean cube, the four-query
identity holds for every triple exactly for signed characters. The acceptance probability is
`1/2 + (1/2) ∑ S, f̂(S)^4`, is one on signed characters, and if it is at least `1 - ε` then the
function is within relative Hamming distance `ε` of a signed character. This is the sign encoding
of O'Donnell, *Analysis of Boolean Functions*, Exercise 1.29(a–c). -/
theorem affinity_test {f : BoolCube n → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) :
    ((∀ x y z, f x * f y * f z = f (cubeMul (cubeMul x y) z)) ↔
      ∃ (S : Finset (Fin n)) (s : ℝ), (s = 1 ∨ s = -1) ∧ f = fun x => s * cubeChi n S x) ∧
    (affinityAcceptProb f = 1 / 2 + 1 / 2 * ∑ S, boolFourierCoeff n f S ^ 4) ∧
    ((∃ (S : Finset (Fin n)) (s : ℝ), (s = 1 ∨ s = -1) ∧ f = fun x => s * cubeChi n S x) →
      affinityAcceptProb f = 1) ∧
    (∀ ε : ℝ, 1 - ε ≤ affinityAcceptProb f → ∃ (S : Finset (Fin n)) (s : ℝ),
      (s = 1 ∨ s = -1) ∧ boolDist f (fun x => s * cubeChi n S x) ≤ ε) := by
  refine ⟨affinity_identity_iff hf, affinityAcceptProb_eq hf, ?_, fun _ => affinity_soundness hf⟩
  intro h
  simp [affinityAcceptProb, (affinity_identity_iff hf).mpr h]

end BooleanCube
