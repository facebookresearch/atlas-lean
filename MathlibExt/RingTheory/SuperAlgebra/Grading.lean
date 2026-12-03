/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.SuperAlgebra.Basic
import Mathlib.Tactic.Module

/-!
# Splitting parity into native graded-algebra pieces

For an involutive endomorphism of an `R`-module with two invertible, averaging
with the identity gives the `+1` and `-1` eigenspace projections. For an algebra
endomorphism these projections supply a native `GradedAlgebra` on its parity
pieces. The subsequent projection identities also accept a caller-supplied
splitting, without assuming invertibility of two.
-/

@[expose] public section

noncomputable section

open scoped DirectSum

universe u v w

namespace Module.End

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
variable [Invertible (2 : R)]

/-- The averaging operator `x ↦ ⅟2 • (x + p x)` for an endomorphism of an
`R`-module, where `R` is commutative and two is invertible. -/
def evenAverage (p : Module.End R M) : Module.End R M :=
  (⅟ (2 : R)) • (LinearMap.id + p)

/-- The complementary averaging operator `x ↦ ⅟2 • (x - p x)` for an
endomorphism of an `R`-module with two invertible. -/
def oddAverage (p : Module.End R M) : Module.End R M :=
  (⅟ (2 : R)) • (LinearMap.id - p)

/-- The even averaging operator has its stated pointwise formula. -/
@[simp]
theorem evenAverage_apply (p : Module.End R M) (x : M) :
    p.evenAverage x = (⅟ (2 : R)) • (x + p x) := rfl

/-- The odd averaging operator has its stated pointwise formula. -/
@[simp]
theorem oddAverage_apply (p : Module.End R M) (x : M) :
    p.oddAverage x = (⅟ (2 : R)) • (x - p x) := rfl

/-- Even and odd averaging sum to the identity, with no involutivity assumption. -/
theorem evenAverage_add_oddAverage (p : Module.End R M) (x : M) :
    p.evenAverage x + p.oddAverage x = x := by
  rw [evenAverage_apply, oddAverage_apply, ← smul_add]
  have h : (x + p x) + (x - p x) = (2 : R) • x := by
    rw [two_smul R]
    abel
  rw [h, smul_smul, invOf_mul_self, one_smul]

/-- For an involutive endomorphism, even averaging lands in its `+1` eigenspace. -/
theorem evenAverage_mem (p : Module.End R M) (hp : Function.Involutive p) (x : M) :
    p.evenAverage x ∈ p.eigenspace 1 := by
  rw [mem_eigenspace_iff, one_smul, evenAverage_apply]
  simp only [map_smul, map_add]
  rw [hp x, add_comm]

/-- For an involutive endomorphism, odd averaging lands in its `-1` eigenspace. -/
theorem oddAverage_mem (p : Module.End R M) (hp : Function.Involutive p) (x : M) :
    p.oddAverage x ∈ p.eigenspace (-1) := by
  rw [mem_eigenspace_iff, neg_one_smul, oddAverage_apply]
  simp only [map_smul, map_sub]
  rw [hp x]
  module

/-- Even averaging fixes an element fixed by the endomorphism. -/
@[simp]
theorem evenAverage_of_fixed (p : Module.End R M) {x : M} (hx : p x = x) :
    p.evenAverage x = x := by
  rw [evenAverage_apply, hx, ← two_smul R, smul_smul, invOf_mul_self, one_smul]

/-- Odd averaging kills an element fixed by the endomorphism. -/
@[simp]
theorem oddAverage_of_fixed (p : Module.End R M) {x : M} (hx : p x = x) :
    p.oddAverage x = 0 := by simp [hx]

/-- Even averaging kills an element negated by the endomorphism. -/
@[simp]
theorem evenAverage_of_negated (p : Module.End R M) {x : M} (hx : p x = -x) :
    p.evenAverage x = 0 := by simp [hx]

/-- Odd averaging fixes an element negated by the endomorphism. -/
@[simp]
theorem oddAverage_of_negated (p : Module.End R M) {x : M} (hx : p x = -x) :
    p.oddAverage x = x := by
  rw [oddAverage_apply, hx, sub_neg_eq_add, ← two_smul R,
    smul_smul, invOf_mul_self, one_smul]

end Module.End

namespace AlgHom

variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]

/-- An involutive algebra endomorphism over a commutative ring with two invertible
has the native direct-sum grading by its two eigenspaces. The decomposition is
`x ↦ of₀(⅟2 • (x+p x)) + of₁(⅟2 • (x-p x))`; recomposition adds the two pieces. -/
@[instance_reducible]
def parityPieceGrading (p : A →ₐ[R] A) (hp : Function.Involutive p)
    [Invertible (2 : R)] : GradedAlgebra p.parityPiece := by
  let e : A →ₗ[R] p.parityPiece 0 :=
    (Module.End.evenAverage p.toLinearMap).codRestrict _ fun x ↦ by
      simpa [parityPiece] using Module.End.evenAverage_mem p.toLinearMap hp x
  let o : A →ₗ[R] p.parityPiece 1 :=
    (Module.End.oddAverage p.toLinearMap).codRestrict _ fun x ↦ by
      simpa [parityPiece] using Module.End.oddAverage_mem p.toLinearMap hp x
  let d : A →ₗ[R] (⨁ i : ZMod 2, p.parityPiece i) :=
    (DirectSum.lof R (ZMod 2) (fun i ↦ p.parityPiece i) 0).comp e +
      (DirectSum.lof R (ZMod 2) (fun i ↦ p.parityPiece i) 1).comp o
  letI : DirectSum.Decomposition p.parityPiece :=
    DirectSum.Decomposition.ofLinearMap p.parityPiece d (by
      ext x
      simpa [d, e, o] using Module.End.evenAverage_add_oddAverage p.toLinearMap x) (by
      apply DirectSum.linearMap_ext
      intro i
      rcases ZMod.eq_zero_or_one i with rfl | rfl
      · ext x
        have hx := (p.mem_parityPiece_zero x).mp x.property
        have he : e (x : A) = x :=
          Subtype.ext (Module.End.evenAverage_of_fixed p.toLinearMap hx)
        have ho : o (x : A) = 0 :=
          Subtype.ext (Module.End.oddAverage_of_fixed p.toLinearMap hx)
        simp [d, he, ho]
      · ext x
        have hx := (p.mem_parityPiece_one x).mp x.property
        have he : e (x : A) = 0 :=
          Subtype.ext (Module.End.evenAverage_of_negated p.toLinearMap hx)
        have ho : o (x : A) = x :=
          Subtype.ext (Module.End.oddAverage_of_negated p.toLinearMap hx)
        simp [d, he, ho])
  exact { toGradedMonoid := inferInstance, toDecomposition := inferInstance }

end AlgHom

namespace GradedAlgebra

variable {R : Type u} [CommSemiring R] {A : Type v} [Semiring A] [Algebra R A]

/-- In any algebra with a supplied `ZMod 2` grading, its two native homogeneous
projections sum to the original element. No parity endomorphism is required. -/
theorem proj_zero_add_proj_one (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] (x : A) :
    GradedAlgebra.proj 𝒜 0 x + GradedAlgebra.proj 𝒜 1 x = x := by
  have h : GradedAlgebra.proj 𝒜 0 + GradedAlgebra.proj 𝒜 1 =
      (LinearMap.id : A →ₗ[R] A) := by
    apply DirectSum.decompose_lhom_ext 𝒜
    intro i
    rcases ZMod.eq_zero_or_one i with rfl | rfl <;> ext x <;>
      simp [GradedAlgebra.proj_apply, DirectSum.decompose_coe, DirectSum.of_eq_of_ne]
  exact LinearMap.congr_fun h x

end GradedAlgebra

namespace AlgHom

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A]
variable (p : A →ₐ[R] A) [GradedAlgebra p.parityPiece]

/-- Under a supplied eigenspace grading, parity on a native projection is the
sign of its degree times that projection. -/
theorem parity_apply_proj (i : ZMod 2) (x : A) :
    p (GradedAlgebra.proj p.parityPiece i x) =
      (-1 : ℤˣ) ^ i • GradedAlgebra.proj p.parityPiece i x :=
  p.apply_of_mem_parityPiece (DirectSum.decompose p.parityPiece x i).property

/-- Under a supplied eigenspace grading, the parity map is the even projection
minus the odd projection. -/
theorem parity_eq_proj_sub (x : A) :
    p x = GradedAlgebra.proj p.parityPiece 0 x - GradedAlgebra.proj p.parityPiece 1 x := by
  calc
    p x = p (GradedAlgebra.proj p.parityPiece 0 x +
        GradedAlgebra.proj p.parityPiece 1 x) :=
      congrArg p (GradedAlgebra.proj_zero_add_proj_one p.parityPiece x).symm
    _ = _ := by
      rw [map_add, p.parity_apply_proj 0 x, p.parity_apply_proj 1 x]
      simp [sub_eq_add_neg]

/-- With two invertible, any supplied eigenspace grading has even projection
`⅟2 • (x+p x)`. The statement retains the caller's native grading. -/
theorem parity_proj_zero_formula [Invertible (2 : R)] (x : A) :
    GradedAlgebra.proj p.parityPiece 0 x = (⅟ (2 : R)) • (x + p x) := by
  calc
    _ = (⅟ (2 : R)) • ((2 : R) • GradedAlgebra.proj p.parityPiece 0 x) := by
      rw [smul_smul, invOf_mul_self, one_smul]
    _ = (⅟ (2 : R)) •
        ((GradedAlgebra.proj p.parityPiece 0 x + GradedAlgebra.proj p.parityPiece 1 x) +
          (GradedAlgebra.proj p.parityPiece 0 x - GradedAlgebra.proj p.parityPiece 1 x)) := by
      congr 1
      rw [two_smul R]
      abel
    _ = _ := by rw [GradedAlgebra.proj_zero_add_proj_one p.parityPiece, p.parity_eq_proj_sub]

/-- With two invertible, any supplied eigenspace grading has odd projection
`⅟2 • (x-p x)`. The statement retains the caller's native grading. -/
theorem parity_proj_one_formula [Invertible (2 : R)] (x : A) :
    GradedAlgebra.proj p.parityPiece 1 x = (⅟ (2 : R)) • (x - p x) := by
  calc
    _ = (⅟ (2 : R)) • ((2 : R) • GradedAlgebra.proj p.parityPiece 1 x) := by
      rw [smul_smul, invOf_mul_self, one_smul]
    _ = (⅟ (2 : R)) •
        ((GradedAlgebra.proj p.parityPiece 0 x + GradedAlgebra.proj p.parityPiece 1 x) -
          (GradedAlgebra.proj p.parityPiece 0 x - GradedAlgebra.proj p.parityPiece 1 x)) := by
      congr 1
      rw [two_smul R]
      abel
    _ = _ := by rw [GradedAlgebra.proj_zero_add_proj_one p.parityPiece, p.parity_eq_proj_sub]

end AlgHom

namespace SuperAlgebra

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A]

/-- The eigenspace grading of a superalgebra when two is invertible in its scalar ring. -/
instance parityGrading (S : SuperAlgebra R A) [Invertible (2 : R)] :
    GradedAlgebra S.parity.parityPiece := S.parity.parityPieceGrading S.involutive

end SuperAlgebra

namespace AlgHom

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A]

/-- With two invertible, the identity parity endomorphism has its native
`+1`/`-1` eigenspace grading, constructed by averaging. -/
instance idParityGrading [Invertible (2 : R)] :
    GradedAlgebra (AlgHom.id R A).parityPiece :=
  (AlgHom.id R A).parityPieceGrading (fun _ ↦ rfl)

end AlgHom

namespace GradedAlgHom

variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {B : Type w} [Ring B] [Algebra R B]
variable {p : A →ₐ[R] A} {q : B →ₐ[R] B}
variable [GradedAlgebra p.parityPiece] [GradedAlgebra q.parityPiece]

/-- A native map between supplied parity eigenspace gradings commutes with parity,
for independent source and target carrier universes. -/
theorem map_parity (f : p.parityPiece →ₐᵍ[R] q.parityPiece) (x : A) :
    f (p x) = q (f x) := by
  induction x using DirectSum.Decomposition.inductionOn p.parityPiece with
  | zero => simp
  | homogeneous a =>
      rename_i i
      rcases ZMod.eq_zero_or_one i with rfl | rfl
      · have ha := (p.mem_parityPiece_zero a).mp a.property
        have hfa : q (f a) = f a :=
          (q.mem_parityPiece_zero (f a)).mp (f.map_mem a.property)
        rw [ha, hfa]
      · have ha := (p.mem_parityPiece_one a).mp a.property
        have hfa : q (f a) = -(f a) :=
          (q.mem_parityPiece_one (f a)).mp (f.map_mem a.property)
        rw [ha, hfa, map_neg]
  | add x y hx hy => simp only [map_add, hx, hy]

end GradedAlgHom
