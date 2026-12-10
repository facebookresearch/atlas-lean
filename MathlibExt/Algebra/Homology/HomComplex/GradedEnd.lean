/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.GradedComposition

/-!
# Graded endomorphism rings of complexes

Finite sums of native Hom-complex cohomology endomorphisms form a ring.
Multiplication follows ordinary endomorphism order: the right factor is
composed first. No graded commutativity assumption is imposed.
The construction uses Mathlib's heterogeneous graded-ring structure.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe g v u

namespace CochainComplex.HomComplex.CohomologyClass

variable {ι : Type g} [AddCommMonoid ι] [DecidableEq ι]
  {C : Type u} [Category.{v} C] [Preadditive C]
  (degree : ι →+ ℤ) (K : CochainComplex C ℤ)

/-- The native heterogeneous ring data for regraded cohomology endomorphisms. -/
instance gradedRing : DirectSum.GRing (Grade degree K K) where
  one := gradeOfHom degree (𝟙 K)
  mul {i j} x y := y.comp x (by simp only [map_add]; omega)
  mul_zero x := zero_comp x _
  zero_mul y := comp_zero y _
  mul_add x y z := add_comp y z x _
  add_mul x y z := comp_add z x y _
  one_mul := by
    rintro ⟨i, x⟩
    change GradedMonoid.mk (0 + i) (x.comp (gradeOfHom degree (𝟙 K)) _) =
      GradedMonoid.mk i x
    simpa only [zero_add, gradeOfHom, map_zero] using congrArg
      (GradedMonoid.mk (A := Grade degree K K) i) (postcomp_id x)
  mul_one := by
    rintro ⟨i, x⟩
    change GradedMonoid.mk (i + 0) ((gradeOfHom degree (𝟙 K)).comp x _) =
      GradedMonoid.mk i x
    simpa only [add_zero, gradeOfHom, map_zero] using congrArg
      (GradedMonoid.mk (A := Grade degree K K) i) (precomp_id x)
  mul_assoc := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩
    change GradedMonoid.mk ((i + j) + k) (z.comp (y.comp x _) _) =
      GradedMonoid.mk (i + (j + k)) ((z.comp y _).comp x _)
    have h := comp_assoc z y x
      (show degree k + degree j = degree (j + k) by simp only [map_add]; omega)
      (show degree j + degree i = degree (i + j) by simp only [map_add]; omega)
      (show degree k + degree j + degree i = degree ((i + j) + k) by
        simp only [map_add]; omega)
    simpa only [add_assoc] using congrArg
      (GradedMonoid.mk (A := Grade degree K K) ((i + j) + k)) h.symm
  natCast n := n • gradeOfHom degree (𝟙 K)
  natCast_zero := by simp
  natCast_succ n := by simp only [add_nsmul, one_nsmul]
  intCast n := n • gradeOfHom degree (𝟙 K)
  intCast_ofNat n := by simp
  intCast_negSucc_ofNat n := by simp

/-- The ring of finite sums of native cohomology endomorphisms. -/
abbrev GradedEnd := Total degree K K

@[simp]
theorem gradedEnd_one : (1 : GradedEnd degree K) = totalOfHom degree (𝟙 K) := rfl

/-- Homogeneous multiplication uses ordinary endomorphism order. -/
theorem include_mul_include {i j : ι} (x : Grade degree K K i) (y : Grade degree K K j) :
    («include» degree x : GradedEnd degree K) * «include» degree y =
      «include» degree (y.comp x (by simp only [map_add]; omega)) := by
  exact DirectSum.of_mul_of x y

/-- Ring multiplication and source-first total composition differ only in argument order. -/
theorem gradedEnd_mul (x y : GradedEnd degree K) : x * y = totalComp degree y x := by
  induction x using DirectSum.induction_on with
  | zero => simp only [zero_mul, totalComp_zero]
  | of i x =>
    induction y using DirectSum.induction_on with
    | zero => simp only [mul_zero, zero_totalComp]
    | of j y =>
      rw [include_mul_include, totalComp_include]
      simp only [add_comm]
    | add y z hy hz => simp only [mul_add, add_totalComp, hy, hz]
  | add x z hx hz => simp only [add_mul, totalComp_add, hx, hz]

/-- Actual degree-zero endomorphisms embed by a unital ring homomorphism. -/
def totalOfEnd : End K →+* GradedEnd degree K where
  toFun f := totalOfHom degree f.asHom
  map_zero' := by change totalOfHom degree (0 : K ⟶ K) = 0; exact totalOfHom_zero degree
  map_one' := rfl
  map_add' f g := by
    change totalOfHom degree (f.asHom + g.asHom) = _
    exact totalOfHom_add degree f.asHom g.asHom
  map_mul' f g := by
    rw [gradedEnd_mul, totalOfHom_comp]
    rfl

@[simp]
theorem totalOfEnd_apply (f : End K) : totalOfEnd degree K f = totalOfHom degree f.asHom := rfl

/-- Powers retain the literal homogeneous degree, as supplied by Mathlib's graded monoid. -/
theorem include_pow {i : ι} (x : Grade degree K K i) (n : ℕ) :
    («include» degree x : GradedEnd degree K) ^ n =
      DirectSum.of (Grade degree K K) (n • i) (GradedMonoid.GMonoid.gnpow n x) :=
  DirectSum.ofPow x n

/-- Zero testing for a homogeneous ring element is exactly native cohomology zero testing. -/
@[simp]
theorem include_eq_zero_iff {i : ι} (x : Grade degree K K i) :
    («include» degree x : GradedEnd degree K) = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply DirectSum.of_injective (Grade degree K K) i
    simpa only [map_zero] using h
  · rintro rfl
    exact map_zero _

/-- Integer grading includes positive and negative degrees without a truncation. -/
abbrev IntegerEnd (K : CochainComplex C ℤ) := GradedEnd (AddMonoidHom.id ℤ) K

/-- Nonnegative grading keeps the same native integer-degree cohomology classes. -/
abbrev PositiveEnd (K : CochainComplex C ℤ) := GradedEnd Int.ofNatHom.toAddMonoidHom K

end CochainComplex.HomComplex.CohomologyClass
