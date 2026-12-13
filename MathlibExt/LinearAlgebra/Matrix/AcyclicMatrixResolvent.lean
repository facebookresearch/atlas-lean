/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.PathTracing
public import Mathlib.Data.Matrix.Basis
import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.LinearCombination

/-!
# Adding one edge to a triangular linear system

The entry in row $i$, column $j$ is the weight from $j$ to $i$. A new edge from $v$ to $u$
feeds back only through the total weight of old paths from $u$ to $v$. The determinant sees
that one scalar. The same scalar equation describes the forced solutions even at resonance,
when an inverse formula would divide by zero. Signed return paths may cancel.
-/

public section

open Matrix

namespace AcyclicMatrixResolvent

variable {R : Type*} [CommRing R] {n : ℕ} {B : Matrix (Fin n) (Fin n) R}

private theorem base_det (hB : ∀ i j, i ≤ j → B i j = 0) : (1 - B).det = 1 := by
  have hl : (1 - B).IsLowerTriangular := fun i j hij => by
    change i < j at hij
    simp [Matrix.sub_apply, hij.ne, hB i j hij.le]
  rw [Matrix.det_of_isLowerTriangular _ hl]; simp [Matrix.sub_apply, hB]

private theorem update_form {ι : Type*} [DecidableEq ι] (u v : ι) (t : R) :
    -(Matrix.single u v t) = Matrix.vecMulVec (Pi.single u (-t)) (Pi.single v 1) := by
  ext i j
  by_cases hi : u = i <;> by_cases hj : v = j <;>
    simp [Matrix.vecMulVec_apply, *, eq_comm]

/-- **The determinant after one feedback edge is one minus its weight times the return sum.**
Let $B$ be a strictly lower triangular $n$-by-$n$ matrix over a commutative ring. Write
$P_{uv}$ for the sum of the products of edge weights along the increasing paths from $u$ to
$v$, counting a trivial path with weight one. After adding $t$ in row $u$, column $v$, the
determinant of $I-(B+tE_{uv})$ is $1-tP_{uv}$.

Source: proved here. -/
theorem feedback_det (hB : ∀ i j, i ≤ j → B i j = 0) (u v : Fin n) (t : R) :
    (1 - (B + Matrix.single u v t)).det =
      1 - t * ∑ p ∈ Matrix.increasingPaths u v, Matrix.pathWeight B p := by
  have hunit : IsUnit (1 - B).det := (base_det hB) ▸ isUnit_one
  rw [← sub_sub, sub_eq_add_neg (1 - B) _, update_form,
    Matrix.det_add_vecMulVec_of_isUnit_det _ _ _ hunit, base_det hB, one_mul,
    single_dotProduct, one_mul]
  simp only [Matrix.mulVec, dotProduct_single, mul_neg,
    Matrix.inv_one_sub_apply_eq_sum_pathWeight hB]
  ring

/-- **All solutions after a one-entry change reduce to a single scalar equation.**
Let $A$ be a finite square matrix over a commutative ring with invertible determinant.
Write $G=A^{-1}$, $c=Gb$ and $g$ for column $u$ of $G$.
A vector $z$ solves $(A-tE_{uv})z=b$ if and only if $z=c+tsg$ for a scalar $s$ satisfying
$(1-tg_v)s=c_v$.

Source: proved here. -/
theorem solutions_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R)
    (hA : IsUnit A.det) (u v : ι) (t : R) (b z : ι → R) :
    (A - Matrix.single u v t) *ᵥ z = b ↔ ∃ s : R,
      (1 - t * A⁻¹ v u) * s = (A⁻¹ *ᵥ b) v ∧ z = A⁻¹ *ᵥ b + (t * s) • A⁻¹.col u := by
  have hleft (w : ι → R) : A⁻¹ *ᵥ A *ᵥ w = w := by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, one_mulVec]
  have hright (w : ι → R) : A *ᵥ A⁻¹ *ᵥ w = w := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, one_mulVec]
  have hcol : A *ᵥ A⁻¹.col u = Pi.single u 1 := by rw [← mulVec_single_one, hright]
  rw [sub_mulVec, Matrix.single_mulVec_eq]
  constructor
  · intro h; have he := congrArg (A⁻¹ *ᵥ ·) (eq_add_of_sub_eq h)
    rw [hleft, mulVec_add, mulVec_smul, mulVec_single_one] at he
    refine ⟨z v, ?_, he⟩
    have hv := congrFun he v
    change z v = (A⁻¹ *ᵥ b) v + (t * z v) * A⁻¹ v u at hv
    linear_combination hv
  · rintro ⟨s, hs, hz⟩
    have hv : z v = s := by
      rw [hz]; change (A⁻¹ *ᵥ b) v + (t * s) * A⁻¹ v u = s; linear_combination -hs
    rw [hv, hz, mulVec_add, hright, mulVec_smul, hcol]; abel

/-- **At a critical feedback weight exactly one scalar compatibility condition remains.**
For a strictly lower triangular matrix $B$ over a commutative ring, put $G=(I-B)^{-1}$. Suppose
$tG_{vu}=1$. Then $(I-B-tE_{uv})z=b$ has a solution exactly when $(Gb)_v=0$. In that case
the solutions are $Gb+tsG_{\cdot u}$, with a unique parameter $s=z_v$ for each solution.

Source: proved here. -/
theorem critical_fiber (hD : ∀ i j, i ≤ j → B i j = 0) (u v : Fin n) (t : R) (b : Fin n → R)
    (ht : t * (1 - B)⁻¹ v u = 1) :
    let G := (1 - B)⁻¹
    ((∃ z, (1 - B - Matrix.single u v t) *ᵥ z = b) ↔ (G *ᵥ b) v = 0) ∧
      ((G *ᵥ b) v = 0 → ∀ s : R, let z := G *ᵥ b + (t * s) • G.col u
        (1 - B - Matrix.single u v t) *ᵥ z = b ∧ z v = s) := by
  intro G
  have hunit : IsUnit (1 - B).det := (base_det hD) ▸ isUnit_one
  have h (z) := solutions_iff (1 - B) hunit u v t b z
  constructor
  · constructor
    · rintro ⟨z, hz⟩; obtain ⟨s, he, -⟩ := (h z).mp hz; simpa [ht] using he.symm
    · intro hb; exact ⟨_, (h _).mpr ⟨0, by simpa [ht] using hb.symm, rfl⟩⟩
  · intro hb s z
    refine ⟨(h z).mpr ⟨s, by simpa [ht] using hb.symm, rfl⟩, ?_⟩
    change (G *ᵥ b) v + (t * s) * G v u = s
    change t * G v u = 1 at ht
    rw [hb, zero_add, mul_right_comm, ht, one_mul]

end AcyclicMatrixResolvent
