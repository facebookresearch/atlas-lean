/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import MathlibExt.LinearAlgebra.Matrix.TransvectionGeneration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A four-transvection bound for `SL₂`

Over any field, the two off-diagonal pivots of a determinant-one `2 × 2` matrix give explicit
products of three transvections. The diagonal case uses the existing four-factor diagonal
identity. Thus every element of `SL₂` lies in any subgroup of `GL₂` containing all upper and
lower transvections.

## References

* Keith Conrad, [*Simplicity of `PSLₙ(F)`*](https://kconrad.math.uconn.edu/blurbs/grouptheory/PSLnsimple.pdf),
  §3, Theorem 3.3 and its proof, p. 4. The diagonal identity and general subgroup-generation
  result are reused from `MathlibExt.LinearAlgebra.Matrix.TransvectionGeneration`.
-/

public section

open Matrix

namespace MathlibExt.GroupTheory.Transvections

variable {F : Type*} [Field F]

private lemma lower_pivot_product {a b c d : F} (hc : c ≠ 0) (hdet : a * d - b * c = 1) :
    Matrix.transvection (0 : Fin 2) 1 ((a - 1) / c) * Matrix.transvection 1 0 c *
      Matrix.transvection 0 1 ((d - 1) / c) = !![a, b; c, d] := by
  have ha : 1 + (a - 1) / c * c = a := by rw [div_mul_cancel₀ _ hc]; ring
  have hd : c * ((d - 1) / c) + 1 = d := by
    rw [mul_comm c, div_mul_cancel₀ _ hc]
    ring
  have hb : (a - 1) / c + a * ((d - 1) / c) = b := by
    rw [← mul_div_assoc, ← add_div, div_eq_iff hc]
    linear_combination hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.single_apply, ha, hd, hb, add_comm]

private lemma upper_pivot_product {a b c d : F} (hb : b ≠ 0) (hdet : a * d - b * c = 1) :
    Matrix.transvection (1 : Fin 2) 0 ((d - 1) / b) * Matrix.transvection 0 1 b *
      Matrix.transvection 1 0 ((a - 1) / b) = !![a, b; c, d] := by
  have ha : 1 + b * ((a - 1) / b) = a := by
    rw [mul_comm b, div_mul_cancel₀ _ hb]
    ring
  have hd : 1 + (d - 1) / b * b = d := by rw [div_mul_cancel₀ _ hb]; ring
  have hc : (d - 1) / b + d * ((a - 1) / b) = c := by
    rw [← mul_div_assoc, ← add_div, div_eq_iff hb]
    linear_combination hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.single_apply, ha, hd, hc, add_comm]

/-- **Every element of $\mathrm{SL}_2(F)$ is a product of at most four elementary transvections.**
For any field $F$, every element of $\mathrm{SL}_2(F)$ is a product of at most four transvections
on the two coordinates. The two positions with distinct indices give the matrices
$\begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix}$ and $\begin{pmatrix} 1 & 0 \\ x & 1 \end{pmatrix}$
for $x \in F$. Any subgroup of $\mathrm{GL}_2(F)$ containing all such transvections contains the
image of $\mathrm{SL}_2(F)$.

See Keith Conrad, *Simplicity of $\mathrm{PSL}_n(F)$*, §3, Theorem 3.3 and its proof, p. 4. -/
theorem exists_transvection_product_length_le_four (A : SpecialLinearGroup (Fin 2) F) :
    (∃ L : List (TransvectionStruct (Fin 2) F), L.length ≤ 4 ∧
      (L.map TransvectionStruct.toMatrix).prod = (A : Matrix (Fin 2) (Fin 2) F)) ∧
    ∀ K : Subgroup (GL (Fin 2) F),
      (∀ (i j : Fin 2) (hij : i ≠ j) (x : F), GeneralLinearGroup.transvection i j hij x ∈ K) →
      SpecialLinearGroup.toGL A ∈ K := by
  constructor
  · let a := (A : Matrix (Fin 2) (Fin 2) F) 0 0
    let b := (A : Matrix (Fin 2) (Fin 2) F) 0 1
    let c := (A : Matrix (Fin 2) (Fin 2) F) 1 0
    let d := (A : Matrix (Fin 2) (Fin 2) F) 1 1
    have hA : (A : Matrix (Fin 2) (Fin 2) F) = !![a, b; c, d] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have hdet : a * d - b * c = 1 := by
      rw [← Matrix.det_fin_two_of, ← hA, SpecialLinearGroup.det_coe]
    by_cases hc : c = 0
    · by_cases hb : b = 0
      · have had : a * d = 1 := by simpa only [hb, zero_mul, sub_zero] using hdet
        have ha : a ≠ 0 := by
          intro h
          rw [h, zero_mul] at had
          exact zero_ne_one had
        have hd : d = a⁻¹ := by
          calc
            d = (a * d) * a⁻¹ := by rw [mul_comm a, mul_assoc, mul_inv_cancel₀ ha, mul_one]
            _ = a⁻¹ := by rw [had, one_mul]
        have hdiag : (A : Matrix (Fin 2) (Fin 2) F) =
            diagonal (fun k => if k = 0 then a else if k = 1 then a⁻¹ else 1) := by
          rw [hA, hb, hc, hd]
          ext i j
          fin_cases i <;> fin_cases j <;> simp
        refine ⟨[⟨1, 0, by decide, (1 - a) / a⟩, ⟨0, 1, by decide, 1⟩,
          ⟨1, 0, by decide, a - 1⟩, ⟨0, 1, by decide, -a⁻¹⟩], by simp, ?_⟩
        rw [hdiag, GeneralLinearGroup.diagonal_pair_eq_transvection_mul
          (p := (0 : Fin 2)) (q := 1) (by decide) ha]
        simp [mul_assoc]
      · refine ⟨[⟨1, 0, by decide, (d - 1) / b⟩, ⟨0, 1, by decide, b⟩,
          ⟨1, 0, by decide, (a - 1) / b⟩], by simp, ?_⟩
        rw [hA]
        simpa [mul_assoc] using upper_pivot_product hb hdet
    · refine ⟨[⟨0, 1, by decide, (a - 1) / c⟩, ⟨1, 0, by decide, c⟩,
        ⟨0, 1, by decide, (d - 1) / c⟩], by simp, ?_⟩
      rw [hA]
      simpa [mul_assoc] using lower_pivot_product hc hdet
  · intro K hK
    have hle : Subgroup.closure
        {g : GL (Fin 2) F | ∃ i j : Fin 2, ∃ x : F, i ≠ j ∧ x ≠ 0 ∧
          (g : Matrix (Fin 2) (Fin 2) F) = Matrix.transvection i j x} ≤ K := by
      rw [Subgroup.closure_le]
      rintro g ⟨i, j, x, hij, -, hg⟩
      have hg' : g = GeneralLinearGroup.transvection i j hij x := Units.ext hg
      rw [hg']
      exact hK i j hij x
    apply hle
    rw [← GeneralLinearGroup.range_toGL_eq_closure_transvections]
    exact ⟨A, rfl⟩

end MathlibExt.GroupTheory.Transvections
