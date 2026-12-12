/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SymmetricPeaksCompositionsSymmetricValleyCompositionsTrivariateGenFun
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Tests for `MathlibExt.Combinatorics.Enumerative.SymmetricPeaksCompositionsSymmetricValleyCompositionsTrivariateGenFun`
-/

namespace MathlibExtTest.Combinatorics.Enumerative.SymmetricPeaksCompositionsSymmetricValleyCompositionsTrivariateGenFun

open MetaMathlibExt PowerSeries

/-- The coefficient of `xⁿ` on the left: the trivariate weight sum over compositions of `n`. -/
private noncomputable def lhsCoeff (n : ℕ) : MvPolynomial (Fin 3) ℤ :=
  PowerSeries.coeff n (PowerSeries.mk fun m => ∑ c : Composition m,
    MvPolynomial.X (0 : Fin 3) ^ c.length * MvPolynomial.X 1 ^ symmetricValleyCount c.blocks *
      MvPolynomial.X 2 ^ symmetricValleyDepthSum c.blocks)

/-- The coefficient of `xⁿ` on the right-hand side. -/
private noncomputable def rhsCoeff (n : ℕ) : MvPolynomial (Fin 3) ℤ :=
  PowerSeries.coeff n (PowerSeries.invOfUnit (1 - ∑ a ∈ Finset.Icc 1 n,
    PowerSeries.X ^ a * PowerSeries.C (MvPolynomial.X (0 : Fin 3)) *
      PowerSeries.invOfUnit (1 - PowerSeries.C (MvPolynomial.X (0 : Fin 3) ^ 2) *
        PowerSeries.X ^ (a + 1) *
        ∑ b ∈ Finset.Ico 1 a,
          PowerSeries.C (MvPolynomial.X (1 : Fin 3) * MvPolynomial.X (2 : Fin 3) ^ (a - b) - 1) *
            PowerSeries.X ^ (b - 1)) 1) 1)

/-- The theorem, restated for the abbreviations. -/
private theorem inst (n : ℕ) : lhsCoeff n = rhsCoeff n :=
  symmetricValley_compositions_trivariate_genFun n

/-- At `n = 0` only the empty composition contributes. -/
private theorem lhsCoeff_zero : lhsCoeff 0 = 1 := by
  simp only [lhsCoeff, PowerSeries.coeff_mk]
  have h : ∀ c : Composition 0, (MvPolynomial.X (0 : Fin 3) ^ c.length *
      MvPolynomial.X 1 ^ symmetricValleyCount c.blocks *
        MvPolynomial.X 2 ^ symmetricValleyDepthSum c.blocks : MvPolynomial (Fin 3) ℤ) = 1 := by
    intro c
    have hb : c.blocks = [] := (Composition.blocks_eq_nil c).mpr rfl
    have hlen : c.length = 0 := by simp [← Composition.blocks_length, hb]
    rw [hb, hlen]
    simp [symmetricValleyCount, symmetricValleyDepthSum]
  rw [Finset.sum_congr rfl (fun c _ => h c)]
  simp [Finset.sum_const, Finset.card_univ, composition_card]

/-- Evaluating at `y = p = d = 1` counts compositions; there are eight of `4`. -/
private theorem eval_lhsCoeff_four :
    MvPolynomial.eval (fun _ => (1 : ℤ)) (lhsCoeff 4) = 8 := by
  simp only [lhsCoeff, PowerSeries.coeff_mk, map_sum]
  have h : ∀ c : Composition 4,
      MvPolynomial.eval (fun _ => (1 : ℤ)) (MvPolynomial.X (0 : Fin 3) ^ c.length *
        MvPolynomial.X 1 ^ symmetricValleyCount c.blocks *
          MvPolynomial.X 2 ^ symmetricValleyDepthSum c.blocks) = 1 := by
    intro c
    simp
  rw [Finset.sum_congr rfl (fun c _ => h c)]
  decide

/-- The evaluation point `y = 1, p = 0, d = 1`, selecting valley-free compositions. -/
private def valleyFreePt : Fin 3 → ℤ := fun i => if i = 1 then 0 else 1

/-- The sixteen compositions of `5`, explicitly. -/
private def c5 : Composition 5 := ⟨[5], by decide, by decide⟩

private def c41 : Composition 5 := ⟨[4, 1], by decide, by decide⟩

private def c32 : Composition 5 := ⟨[3, 2], by decide, by decide⟩

private def c311 : Composition 5 := ⟨[3, 1, 1], by decide, by decide⟩

private def c23 : Composition 5 := ⟨[2, 3], by decide, by decide⟩

private def c221 : Composition 5 := ⟨[2, 2, 1], by decide, by decide⟩

private def c212 : Composition 5 := ⟨[2, 1, 2], by decide, by decide⟩

private def c2111 : Composition 5 := ⟨[2, 1, 1, 1], by decide, by decide⟩

private def c14 : Composition 5 := ⟨[1, 4], by decide, by decide⟩

private def c131 : Composition 5 := ⟨[1, 3, 1], by decide, by decide⟩

private def c122 : Composition 5 := ⟨[1, 2, 2], by decide, by decide⟩

private def c1211 : Composition 5 := ⟨[1, 2, 1, 1], by decide, by decide⟩

private def c113 : Composition 5 := ⟨[1, 1, 3], by decide, by decide⟩

private def c1121 : Composition 5 := ⟨[1, 1, 2, 1], by decide, by decide⟩

private def c1112 : Composition 5 := ⟨[1, 1, 1, 2], by decide, by decide⟩

private def c11111 : Composition 5 := ⟨[1, 1, 1, 1, 1], by decide, by decide⟩

/-- The sixteen compositions of `5` as a finset. -/
private def comps5 : Finset (Composition 5) :=
  {c5, c41, c32, c311, c23, c221, c212, c2111, c14, c131, c122, c1211, c113, c1121, c1112,
    c11111}

/-- The explicit finset is all of `univ`. -/
private theorem univ_comps5 : Finset.univ = comps5 := by
  have hcard : comps5.card = 16 := by decide
  have hcard' : Fintype.card (Composition 5) = 16 := by rw [composition_card]; decide
  have h : comps5.card = Fintype.card (Composition 5) := by rw [hcard, hcard']
  exact (Finset.eq_univ_of_card comps5 h).symm

/-- At `y = 1, p = 0, d = 1` the coefficient counts valley-free compositions; fifteen of `5`
are valley-free (`2 1 2` is the only one with a symmetric valley). -/
private theorem eval_valleyFree_lhsCoeff_five :
    MvPolynomial.eval valleyFreePt (lhsCoeff 5) = 15 := by
  simp only [lhsCoeff, PowerSeries.coeff_mk, map_sum]
  have h : ∀ c : Composition 5, MvPolynomial.eval valleyFreePt
      (MvPolynomial.X (0 : Fin 3) ^ c.length * MvPolynomial.X 1 ^ symmetricValleyCount c.blocks *
        MvPolynomial.X 2 ^ symmetricValleyDepthSum c.blocks) =
      (if symmetricValleyCount c.blocks = 0 then (1 : ℤ) else 0) := by
    intro c
    have f0 : valleyFreePt 0 = 1 := by decide
    have f1 : valleyFreePt 1 = 0 := by decide
    have f2 : valleyFreePt 2 = 1 := by decide
    simp only [map_mul, map_pow, MvPolynomial.eval_X, f0, f1, f2]
    by_cases hsv : symmetricValleyCount c.blocks = 0 <;> simp [hsv]
  rw [Finset.sum_congr rfl (fun c _ => h c), univ_comps5]
  decide

/-- The evaluation point `y = p = 1, d = 2`, keeping the depth variable visible. -/
private def depthPt : Fin 3 → ℤ := fun i => if i = 2 then 2 else 1

/-- The thirty-two compositions of `6`, explicitly. -/
private def c6 : Composition 6 := ⟨[6], by decide, by decide⟩

private def c15 : Composition 6 := ⟨[1, 5], by decide, by decide⟩

private def c24 : Composition 6 := ⟨[2, 4], by decide, by decide⟩

private def c114 : Composition 6 := ⟨[1, 1, 4], by decide, by decide⟩

private def c33 : Composition 6 := ⟨[3, 3], by decide, by decide⟩

private def c123 : Composition 6 := ⟨[1, 2, 3], by decide, by decide⟩

private def c213 : Composition 6 := ⟨[2, 1, 3], by decide, by decide⟩

private def c1113 : Composition 6 := ⟨[1, 1, 1, 3], by decide, by decide⟩

private def c42 : Composition 6 := ⟨[4, 2], by decide, by decide⟩

private def c132 : Composition 6 := ⟨[1, 3, 2], by decide, by decide⟩

private def c222 : Composition 6 := ⟨[2, 2, 2], by decide, by decide⟩

private def c1122 : Composition 6 := ⟨[1, 1, 2, 2], by decide, by decide⟩

private def c312 : Composition 6 := ⟨[3, 1, 2], by decide, by decide⟩

private def c1212 : Composition 6 := ⟨[1, 2, 1, 2], by decide, by decide⟩

private def c2112 : Composition 6 := ⟨[2, 1, 1, 2], by decide, by decide⟩

private def c11112 : Composition 6 := ⟨[1, 1, 1, 1, 2], by decide, by decide⟩

private def c51 : Composition 6 := ⟨[5, 1], by decide, by decide⟩

private def c141 : Composition 6 := ⟨[1, 4, 1], by decide, by decide⟩

private def c231 : Composition 6 := ⟨[2, 3, 1], by decide, by decide⟩

private def c1131 : Composition 6 := ⟨[1, 1, 3, 1], by decide, by decide⟩

private def c321 : Composition 6 := ⟨[3, 2, 1], by decide, by decide⟩

private def c1221 : Composition 6 := ⟨[1, 2, 2, 1], by decide, by decide⟩

private def c2121 : Composition 6 := ⟨[2, 1, 2, 1], by decide, by decide⟩

private def c11121 : Composition 6 := ⟨[1, 1, 1, 2, 1], by decide, by decide⟩

private def c411 : Composition 6 := ⟨[4, 1, 1], by decide, by decide⟩

private def c1311 : Composition 6 := ⟨[1, 3, 1, 1], by decide, by decide⟩

private def c2211 : Composition 6 := ⟨[2, 2, 1, 1], by decide, by decide⟩

private def c11211 : Composition 6 := ⟨[1, 1, 2, 1, 1], by decide, by decide⟩

private def c3111 : Composition 6 := ⟨[3, 1, 1, 1], by decide, by decide⟩

private def c12111 : Composition 6 := ⟨[1, 2, 1, 1, 1], by decide, by decide⟩

private def c21111 : Composition 6 := ⟨[2, 1, 1, 1, 1], by decide, by decide⟩

private def c111111 : Composition 6 := ⟨[1, 1, 1, 1, 1, 1], by decide, by decide⟩

/-- The thirty-two compositions of `6` as a finset. -/
private def comps6 : Finset (Composition 6) :=
  {c6, c15, c24, c114, c33, c123, c213, c1113, c42, c132, c222, c1122, c312, c1212, c2112,
    c11112, c51, c141, c231, c1131, c321, c1221, c2121, c11121, c411, c1311, c2211, c11211,
    c3111, c12111, c21111, c111111}

/-- The explicit finset is all of `univ`. -/
private theorem univ_comps6 : Finset.univ = comps6 := by
  have hcard : comps6.card = 32 := by decide
  have hcard' : Fintype.card (Composition 6) = 32 := by rw [composition_card]; decide
  have h : comps6.card = Fintype.card (Composition 6) := by rw [hcard, hcard']
  exact (Finset.eq_univ_of_card comps6 h).symm

/-- At `y = p = 1, d = 2` the coefficient sums `2 ^ dsv` over the compositions of `6`:
`1 2 1 2` and `2 1 2 1` contribute `2` each, and the other thirty contribute `1` each,
for a total of `34`. -/
private theorem eval_depth_lhsCoeff_six :
    MvPolynomial.eval depthPt (lhsCoeff 6) = 34 := by
  simp only [lhsCoeff, PowerSeries.coeff_mk, map_sum]
  have h : ∀ c : Composition 6, MvPolynomial.eval depthPt
      (MvPolynomial.X (0 : Fin 3) ^ c.length * MvPolynomial.X 1 ^ symmetricValleyCount c.blocks *
        MvPolynomial.X 2 ^ symmetricValleyDepthSum c.blocks) =
      2 ^ symmetricValleyDepthSum c.blocks := by
    intro c
    have f0 : depthPt 0 = 1 := by decide
    have f1 : depthPt 1 = 1 := by decide
    have f2 : depthPt 2 = 2 := by decide
    simp only [map_mul, map_pow, MvPolynomial.eval_X, f0, f1, f2, one_pow, one_mul]
  rw [Finset.sum_congr rfl (fun c _ => h c), univ_comps6]
  decide

/-- The evaluation point `y = 1, p = 2, d = 3`, keeping count and depth visible jointly. -/
private def jointPt : Fin 3 → ℤ := fun i => if i = 1 then 2 else if i = 2 then 3 else 1

/-- At `y = 1, p = 2, d = 3` the coefficient sums `2 ^ sv * 3 ^ dsv` over the compositions
of `6`: `1 2 1 2` and `2 1 2 1` contribute `6` each, and the other thirty contribute `1`
each, for a total of `42`. -/
private theorem eval_joint_lhsCoeff_six :
    MvPolynomial.eval jointPt (lhsCoeff 6) = 42 := by
  simp only [lhsCoeff, PowerSeries.coeff_mk, map_sum]
  have h : ∀ c : Composition 6, MvPolynomial.eval jointPt
      (MvPolynomial.X (0 : Fin 3) ^ c.length * MvPolynomial.X 1 ^ symmetricValleyCount c.blocks *
        MvPolynomial.X 2 ^ symmetricValleyDepthSum c.blocks) =
      2 ^ symmetricValleyCount c.blocks * 3 ^ symmetricValleyDepthSum c.blocks := by
    intro c
    have f0 : jointPt 0 = 1 := by decide
    have f1 : jointPt 1 = 2 := by decide
    have f2 : jointPt 2 = 3 := by decide
    simp only [map_mul, map_pow, MvPolynomial.eval_X, f0, f1, f2, one_pow, one_mul]
  rw [Finset.sum_congr rfl (fun c _ => h c), univ_comps6]
  decide

/-- The evaluation point `y = 2, p = d = 1`, keeping the length variable visible. -/
private def lengthPt : Fin 3 → ℤ := fun i => if i = 0 then 2 else 1

/-- The four compositions of `3`, explicitly. -/
private def c3 : Composition 3 := ⟨[3], by decide, by decide⟩

private def c21 : Composition 3 := ⟨[2, 1], by decide, by decide⟩

private def c12 : Composition 3 := ⟨[1, 2], by decide, by decide⟩

private def c111 : Composition 3 := ⟨[1, 1, 1], by decide, by decide⟩

/-- The four compositions of `3` as a finset. -/
private def comps3 : Finset (Composition 3) := {c3, c21, c12, c111}

/-- The explicit finset is all of `univ`. -/
private theorem univ_comps3 : Finset.univ = comps3 := by
  have hcard : comps3.card = 4 := by decide
  have hcard' : Fintype.card (Composition 3) = 4 := by rw [composition_card]; decide
  have h : comps3.card = Fintype.card (Composition 3) := by rw [hcard, hcard']
  exact (Finset.eq_univ_of_card comps3 h).symm

/-- At `y = 2, p = d = 1` the coefficient sums `2 ^ length` over the compositions of `3`:
the lengths `1`, `2`, `2` and `3` contribute `2 + 4 + 4 + 8`, for a total of `18`. -/
private theorem eval_length_lhsCoeff_three :
    MvPolynomial.eval lengthPt (lhsCoeff 3) = 18 := by
  simp only [lhsCoeff, PowerSeries.coeff_mk, map_sum]
  have h : ∀ c : Composition 3, MvPolynomial.eval lengthPt
      (MvPolynomial.X (0 : Fin 3) ^ c.length * MvPolynomial.X 1 ^ symmetricValleyCount c.blocks *
        MvPolynomial.X 2 ^ symmetricValleyDepthSum c.blocks) =
      2 ^ c.length := by
    intro c
    have f0 : lengthPt 0 = 2 := by decide
    have f1 : lengthPt 1 = 1 := by decide
    have f2 : lengthPt 2 = 1 := by decide
    simp only [map_mul, map_pow, MvPolynomial.eval_X, f0, f1, f2, one_pow, mul_one]
  rw [Finset.sum_congr rfl (fun c _ => h c), univ_comps3]
  decide

-- The `n = 0` instance: only the empty composition contributes.
example : rhsCoeff 0 = 1 := by
  rw [← inst 0]
  exact lhsCoeff_zero

-- Evaluating the `n = 4` instance at `y = p = d = 1` counts the eight compositions of `4`.
example : MvPolynomial.eval (fun _ => (1 : ℤ)) (rhsCoeff 4) = 8 := by
  rw [← inst 4]
  exact eval_lhsCoeff_four

-- Evaluating the `n = 5` instance at `y = 1, p = 0, d = 1` counts valley-free compositions.
example : MvPolynomial.eval valleyFreePt (rhsCoeff 5) = 15 := by
  rw [← inst 5]
  exact eval_valleyFree_lhsCoeff_five

-- Evaluating the `n = 6` instance at `y = p = 1, d = 2` sums `2 ^ dsv`, for a total of `34`.
example : MvPolynomial.eval depthPt (rhsCoeff 6) = 34 := by
  rw [← inst 6]
  exact eval_depth_lhsCoeff_six

-- Evaluating the `n = 6` instance at `y = 1, p = 2, d = 3` sums `2 ^ sv * 3 ^ dsv`, for `42`.
example : MvPolynomial.eval jointPt (rhsCoeff 6) = 42 := by
  rw [← inst 6]
  exact eval_joint_lhsCoeff_six

-- Evaluating the `n = 3` instance at `y = 2, p = d = 1` sums `2 ^ length`, for `18`.
example : MvPolynomial.eval lengthPt (rhsCoeff 3) = 18 := by
  rw [← inst 3]
  exact eval_length_lhsCoeff_three

end MathlibExtTest.Combinatorics.Enumerative.SymmetricPeaksCompositionsSymmetricValleyCompositionsTrivariateGenFun
