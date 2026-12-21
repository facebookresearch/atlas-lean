/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.IrrationalSlope.Generators
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

/-!
# Integer matrix coordinates for all additive homomorphisms and the continuity condition
-/

public noncomputable section
open Function Matrix Topology
namespace Topology.IrrationalSlope

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ

/-- **Integer matrix acting on $\mathbb Z^2$.** The additive map $v\mapsto Av$ for a $2\times2$
integer matrix $A$. -/
@[expose]
def lattice (A : Mat) : (ℤ × ℤ) →+ (ℤ × ℤ) :=
  let e := (LinearEquiv.finTwoArrow ℤ ℤ).toAddEquiv
  e.toAddMonoidHom.comp ((Matrix.mulVecLin A).toAddMonoidHom.comp e.symm.toAddMonoidHom)

lemma lattice_read (A : Mat) (i j : ℤ) : lattice A (i,j) =
    (A 0 0*i+A 0 1*j,A 1 0*i+A 1 1*j) := by
  apply Prod.ext <;>
    simp [lattice,Matrix.mulVec,dotProduct,Fin.sum_univ_two,LinearEquiv.finTwoArrow]

lemma lattice_onto (A : Mat) : Surjective (lattice A) ↔ IsUnit A.det := by
  let e := LinearEquiv.finTwoArrow ℤ ℤ
  change Surjective ((e : (Fin 2 → ℤ) → ℤ × ℤ) ∘ A.mulVec ∘ e.symm) ↔ _
  rw [EquivLike.comp_surjective,EquivLike.surjective_comp,
    Matrix.mulVec_surjective_iff_isUnit,Matrix.isUnit_iff_isUnit_det]

/-- **Additive map given by a matrix.** The additive map from `groupAt a` to `groupAt b` that is
`lattice A` in the integer coordinates of both groups. -/
@[expose]
def send {a b : ℝ} (ha : Irrational a) (hb : Irrational b) (A : Mat) : groupAt a →+ groupAt b :=
  (coordinates hb).toAddMonoidHom.comp ((lattice A).comp (coordinates ha).symm.toAddMonoidHom)

lemma send_read {a b : ℝ} (ha : Irrational a) (hb : Irrational b) (A : Mat) (i j : ℤ) :
    send ha hb A (coordinates ha (i,j)) = coordinates hb (lattice A (i,j)) := by simp [send]

lemma send_onto {a b : ℝ} (ha : Irrational a) (hb : Irrational b) (A : Mat) :
    Surjective (send ha hb A) ↔ IsUnit A.det := by
  change Surjective ((coordinates hb) ∘ lattice A ∘ (coordinates ha).symm) ↔ _
  rw [EquivLike.comp_surjective,EquivLike.surjective_comp,lattice_onto]

lemma all_maps {a b : ℝ} (ha : Irrational a) (hb : Irrational b) (f : groupAt a →+ groupAt b) :
    ∃ A : Mat, f = send ha hb A := by
  let r := (coordinates hb).symm (f (coordinates ha (1,0)))
  let s := (coordinates hb).symm (f (coordinates ha (0,1)))
  let A : Mat := !![r.1,s.1;r.2,s.2]
  have col₁ : send ha hb A (coordinates ha (1,0)) = f (coordinates ha (1,0)) := by
    rw [send_read,lattice_read]; simp [A,r]
  have col₂ : send ha hb A (coordinates ha (0,1)) = f (coordinates ha (0,1)) := by
    rw [send_read,lattice_read]; simp [A,s]
  use A; ext x; obtain ⟨⟨i,j⟩,rfl⟩ := (coordinates ha).surjective x
  rw [expand ha f,expand ha (send ha hb A),col₁,col₂]

/-- **A single slope equation selects the continuous integer matrices between two real subgroups.**
For irrational $a,b$, take an integer matrix with columns $(m,n)$ and $(p,q)$ in the bases
$(1,a)$ and $(1,b)$ of the two additive subgroups. Its additive map is continuous exactly
when $(m+nb)a=p+qb$. This includes the zero map; no determinant condition applies to continuity.

Source: Derived here for the counterexample requested in the direct-product problem posed as
an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28, Problem 28.23x, printed p. 154.
-/
theorem matrix_test {a b : ℝ} (ha : Irrational a) (hb : Irrational b) (A : Mat) :
    Continuous (send ha hb A) ↔ ((A 0 0 : ℝ)+A 1 0*b)*a = (A 0 1 : ℝ)+A 1 1*b := by
  rw [IsInducing.subtypeVal.continuous_iff]
  change Continuous ((groupAt b).subtype.comp (send ha hb A)) ↔ _
  rw [generator_test ha]; simp [send_read,lattice_read,coe_coordinates,eq_comm]

lemma send_scalar {a b : ℝ} (ha : Irrational a) (hb : Irrational b) (A : Mat)
    (hc : Continuous (send ha hb A)) (x : groupAt a) :
    (send ha hb A x).val = ((A 0 0 : ℝ) + A 1 0 * b) * x.val := by
  obtain ⟨c,h,_⟩ := (scalar_to_subgroup (dense_group ha) (send ha hb A)).mp hc
  have col := h (coordinates ha (1,0)); rw [send_read,lattice_read] at col
  have eq : (A 0 0 : ℝ) + A 1 0 * b = c := by simpa [coe_coordinates] using col
  rw [h,eq]

lemma matrix_unique {a b : ℝ} (ha : Irrational a) (hb : Irrational b) {A B : Mat}
    (eq : send ha hb A = send ha hb B) : A = B := by
  have col (i j : ℤ) := DFunLike.congr_fun eq (coordinates ha (i,j))
  have h₀ := col 1 0; have h₁ := col 0 1
  simp only [send_read,AddEquiv.apply_eq_iff_eq,lattice_read,mul_one,mul_zero,add_zero,zero_add,
    Prod.mk.injEq] at h₀ h₁
  ext i j; fin_cases i <;> fin_cases j <;> tauto

end Topology.IrrationalSlope
