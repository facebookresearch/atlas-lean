/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.TracelessRotation.Walls
import Mathlib.Algebra.CubicDiscriminant
import MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence
import Mathlib.Tactic

/-!
# Reading repeated-spectrum strata from the matrix without choosing an eigenframe
-/

public noncomputable section
open Matrix Set Function Topology NNReal Polynomial
namespace Topology.TracelessRotation

local notation "G" => specialOrthogonalGroup (Fin 3) ℝ

/-- **Half the trace of the square.** The invariant $p=\operatorname{tr}(A^2)/2$. -/
@[expose]
def powerSum (A : space) := (A.val * A.val).trace / 2

lemma power_invariant (R : G) (A : space) : powerSum (R • A) = powerSum A := by
  unfold powerSum; rw [rotate_read]
  have h : R.val*A.val*R.valᵀ*(R.val*A.val*R.valᵀ) = R.val*(A.val*A.val)*R.valᵀ := by
    have l := orthoL R; simp only [← Matrix.mul_assoc] at *
    calc
      _ = R.val*A.val*(R.valᵀ*R.val)*A.val*R.valᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [l,mul_one]
  rw [h,trace_mul_cycle,orthoL,one_mul]

lemma det_invariant (R : G) (A : space) : (R • A).val.det = A.val.det := by
  simpa only [rotate_read, transpose_transpose] using
    MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence.det_congr_of_mem_orthogonalGroup
      A.val R.valᵀ ((mem_orthogonalGroup_iff _ _).mpr (by rw [transpose_transpose, orthoL]))

private lemma diagP (u : ℝ≥0 × ℝ≥0) : powerSum (sectionMatrix u) =
    ((levels u 0)^2 + (levels u 1)^2 + (levels u 2)^2)/2 := by
  simp [powerSum,sectionMatrix,diagonal_mul_diagonal,trace_diagonal,Fin.sum_univ_three,sq]

private lemma diagQ (u : ℝ≥0 × ℝ≥0) : (sectionMatrix u).val.det =
    levels u 0 * levels u 1 * levels u 2 := by simp [sectionMatrix,det_diagonal,Fin.prod_univ_three]

lemma charpoly_read (A : space) : A.val.charpoly = X^3 - C (powerSum A)*X - C A.val.det := by
  obtain ⟨u,⟨R,rfl⟩,_⟩ := unique_gaps A
  rw [charpoly_rotation,power_invariant,det_invariant,diagP,diagQ]
  let d := levels u
  change (diagonal d).charpoly = _
  have z : d 0 + d 1 + d 2 = 0 := by simpa [Fin.sum_univ_three,d] using levels_sum u
  have p : ((d 0)^2 + (d 1)^2 + (d 2)^2)/2 = -(d 0*d 1+d 0*d 2+d 1*d 2) := by
    linear_combination (d 0+d 1+d 2)/2 * z
  have sumC := congrArg (C : ℝ → ℝ[X]) z
  simp only [map_add,map_zero] at sumC
  rw [charpoly_diagonal,Fin.prod_univ_three,p]; simp only [map_neg,map_add,map_mul]
  change (X-C (d 0))*(X-C (d 1))*(X-C (d 2)) = _
  linear_combination -(X^2)*sumC

lemma marked_orbit (A B : space) : A ∈ MulAction.orbit G B ↔
    powerSum A = powerSum B ∧ A.val.det = B.val.det := by
  constructor
  · rintro ⟨R,rfl⟩; exact ⟨power_invariant R B,det_invariant R B⟩
  · rintro ⟨p,q⟩; rw [orbit_iff,charpoly_read,charpoly_read,p,q]

/-- **The cubic discriminant vanishes exactly on the two boundary rays of the rotation quotient.**
For a real symmetric trace-zero three-by-three matrix let $p=\operatorname{tr}(A^2)/2$ and
$q=\det A$. At its ordered gap pair $(u,v)$ the value $4p^3-27q^2$ is $u^2v^2(u+v)^2$.
Thus it is positive on the distinct-spectrum stratum and zero precisely where levels coincide,
including the origin.

Source: Derived here for the orbit and isotropy problems posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.10x, printed p. 158.
-/
theorem discriminant (A : space) :
    let g := quadrant (Quotient.mk _ A)
    4*(powerSum A)^3 - 27*A.val.det^2 = ((g.1 : ℝ)*g.2*(g.1+g.2))^2 ∧
    (4*(powerSum A)^3 - 27*A.val.det^2 = 0 ↔ g.1 = 0 ∨ g.2 = 0) := by
  intro g; have orb := (orbit_coordinates A g).mp rfl
  obtain ⟨R,hR⟩ := orb
  let P : Cubic ℝ := ⟨1,0,-powerSum A,-A.val.det⟩
  have poly : P.toPoly = A.val.charpoly := by
    rw [charpoly_read]; simp [P,Cubic.toPoly,sub_eq_add_neg]
  have roots : (Cubic.map (RingHom.id ℝ) P).roots =
      {levels g 0,levels g 1,levels g 2} := by
    rw [Cubic.map_roots,Polynomial.map_id,poly,← hR,charpoly_rotation]
    change (diagonal (levels g)).charpoly.roots = _
    rw [charpoly_diagonal,Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_sub_C_ne_zero _))]
    simp; rfl
  have native := Cubic.discr_eq_prod_three_roots (P := P) (by norm_num [P]) roots
  have eq : 4*(powerSum A)^3 - 27*A.val.det^2 = ((g.1 : ℝ)*g.2*(g.1+g.2))^2 := by
    change P.discr = (1*1*(levels g 0-levels g 1)*(levels g 0-levels g 2)*
      (levels g 1-levels g 2))^2 at native
    calc
      _ = P.discr := by simp [P,Cubic.discr]; ring
      _ = _ := native.trans (by simp [levels]; ring)
  refine ⟨eq,?_⟩; rw [eq]; constructor
  · intro h; by_contra! ne
    have a : 0 < (g.1 : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ne.1)
    have b : 0 < (g.2 : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ne.2)
    exact (by positivity : 0 < ((g.1 : ℝ)*g.2*(g.1+g.2))^2).ne' h
  · rintro (h|h) <;> simp [h]

end Topology.TracelessRotation
