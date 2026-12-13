/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.PolynomialLattice.Polynomial
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic

/-!
# The tensor square of the actual integral polynomial lattice
-/

public noncomputable section
open Polynomial AddSubgroup TensorProduct
open scoped TensorProduct
namespace PolynomialLattice
variable (r : ℕ → ℚ)

private def outer (f g : ℚ[X]) : ℚ[X][X] := f.map C * C g
private lemma outer_read (f g : ℚ[X]) (i j : ℕ) :
    ((outer f g).coeff i).coeff j = f.coeff i * g.coeff j := by
  simp [outer, coeff_mul_C]

def tensorComparison (L : AddSubgroup ℚ[X]) : (L ⊗[ℤ] L) →ₗ[ℤ] ℚ[X][X] :=
  let left :=
    ((Polynomial.mapRingHom (C : ℚ →+* ℚ[X])).toAddMonoidHom.comp L.subtype).toIntLinearMap
  let right := ((C : ℚ[X] →+* ℚ[X][X]).toAddMonoidHom.comp L.subtype).toIntLinearMap
  (LinearMap.mul' ℤ ℚ[X][X]).comp (TensorProduct.map left right)

lemma tensorComparison_tmul (L : AddSubgroup ℚ[X]) (f g : L) :
    tensorComparison L (f ⊗ₜ[ℤ] g) = f.val.map C * C g.val := by
  unfold tensorComparison
  rfl

private lemma pure_read (f g : lattice r) :
    tensorComparison (lattice r) (f ⊗ₜ[ℤ] g) = outer f.val g.val := tensorComparison_tmul ..

private lemma multiple_product {a b x y : ℚ} (h : x ∈ zmultiples a) (h' : y ∈ zmultiples b) :
    x * y ∈ zmultiples (a * b) := by
  obtain ⟨i,rfl⟩ := mem_zmultiples_iff.mp h; obtain ⟨j,rfl⟩ := mem_zmultiples_iff.mp h'
  rw [smul_mul_assoc, mul_smul_comm]; exact (zmultiples _).zsmul_mem ((zmultiples _).zsmul_mem
    (mem_zmultiples _) _) _

private lemma tensor_mem (w : lattice r ⊗[ℤ] lattice r) :
    tensorComparison (lattice r) w ∈ square r := by
  induction w using TensorProduct.inductionOn with
  | tmul f g =>
    intro i j; rw [pure_read, outer_read]; exact multiple_product (f.property i) (g.property j)
  | add x y hx hy => rw [map_add]; exact (square r).add_mem hx hy

lemma double_monomial (i j : ℕ) :
    tensorComparison (lattice r) (generator r i ⊗ₜ[ℤ] generator r j) =
    monomial i (monomial j (r i * r j)) := by
  ext k l; rw [pure_read, outer_read]; change
    (monomial i (r i)).coeff k * (monomial j (r j)).coeff l = _
  by_cases hi : i = k <;> by_cases hj : j = l <;> simp [hi, hj]

/-- **The integral tensor square is exactly the bivariate coefficient lattice.**
Let $L=\bigoplus_n\mathbb Z r_n x^n$. Map the tensor of two members of $L$ to their product
in separate variables. Its
image consists precisely of the bivariate rational polynomials whose coefficient in every
bidegree $(i,j)$ is an integral multiple of $r_i r_j$.

Source: Derived here for the classification posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 16, printed p. 292. -/
lemma tensor_range : (tensorComparison (lattice r)).range.toAddSubgroup = square r := by
  ext q; constructor
  · rintro ⟨w,rfl⟩; exact tensor_mem r w
  · intro h; change q ∈ (tensorComparison (lattice r)).range
    rw [q.as_sum_support]; apply Submodule.sum_mem; intro i _
    rw [(q.coeff i).as_sum_support, map_sum]; apply Submodule.sum_mem; intro j _
    obtain ⟨z,hz⟩ := mem_zmultiples_iff.mp (h i j)
    refine ⟨z • (generator r i ⊗ₜ[ℤ] generator r j), ?_⟩
    rw [map_smul, double_monomial, ← hz, map_zsmul, map_zsmul]

end PolynomialLattice
