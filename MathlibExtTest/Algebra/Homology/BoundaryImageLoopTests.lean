/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OutgoingBoundarySequence
public import MathlibExt.Algebra.Category.ModuleCat.DoubleExact
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Tactic

/-!
# Actual square-zero loop clients over ZMod 4

The loop differential is multiplication by two. Its image and cycles are
nonzero, its homology is zero, and multiplication by three is a nonidentity
complex automorphism with identity image/cycle coordinates. The zero-target
quasi-isomorphism is an explicit negative control for boundary invariance.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace BoundaryImageLoopClients

abbrev R := ZMod 4
abbrev M := ModuleCat.of R R

def scalar (a : R) : M ⟶ M :=
  ModuleCat.ofHom (a • (LinearMap.id : R →ₗ[R] R))

@[simp] theorem scalar_apply (a x : R) : scalar a x = a * x := rfl

theorem scalar_comp (a b : R) : scalar a ≫ scalar b = scalar (b * a) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change b * (a * x) = (b * a) * x
  ring

theorem two_square : scalar (2 : R) ≫ scalar (2 : R) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 : R) * ((2 : R) * x) = 0
  calc
    (2 : R) * ((2 : R) * x) = (4 : R) * x := by ring
    _ = 0 := by norm_num

theorem two_kernel (x : R) : (2 : R) * x = 0 ↔ x = 0 ∨ x = 2 := by
  fin_cases x <;> decide

theorem two_range_kernel :
    LinearMap.range (scalar (2 : R)).hom = LinearMap.ker (scalar (2 : R)).hom := by
  ext x
  change (∃ y : R, (2 : R) * y = x) ↔ (2 : R) * x = 0
  fin_cases x <;> decide

theorem three_on_two_kernel (x : R) (hx : (2 : R) * x = 0) : (3 : R) * x = x := by
  rcases (two_kernel x).1 hx with rfl | rfl <;> decide

/-- A real loop, including a client whose index universe is larger than the module universe. -/
def loopComplex (ι : Type w) [Subsingleton ι] :
    HomologicalComplex (ModuleCat R) (ComplexShape.refl ι) where
  X _ := M
  d _ _ := scalar (2 : R)
  shape i j h := False.elim (h (Subsingleton.elim i j))
  d_comp_d' _ _ _ _ _ := two_square

def loopEnd (ι : Type w) [Subsingleton ι] (a : R) : loopComplex ι ⟶ loopComplex ι where
  f _ := scalar a
  comm' _ _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (2 : R) * (a * x) = a * ((2 : R) * x)
    ring

abbrev Loop := loopComplex Unit
abbrev loopShape := ComplexShape.refl Unit

@[simp] theorem loop_dFrom : Loop.dFrom () = scalar (2 : R) := rfl

def loopIsoThree : Loop ≅ Loop where
  hom := loopEnd Unit (3 : R)
  inv := loopEnd Unit (3 : R)
  hom_inv_id := by
    ext j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (3 : R) * ((3 : R) * x) = x
    fin_cases x <;> decide
  inv_hom_id := by
    ext j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (3 : R) * ((3 : R) * x) = x
    fin_cases x <;> decide

theorem loopEnd_three_ne_id : loopEnd Unit (3 : R) ≠ 𝟙 Loop := by
  intro h
  have hx := congrArg (fun f : Loop ⟶ Loop => f.f () (1 : R)) h
  change (3 : R) * 1 = 1 at hx
  norm_num at hx

theorem loopEnd_two_ne_zero : loopEnd Unit (2 : R) ≠ 0 := by
  intro h
  have hx := congrArg (fun f : Loop ⟶ Loop => f.f () (1 : R)) h
  change (2 : R) * 1 = 0 at hx
  norm_num at hx

def boundaryWitness : Loop.boundaryFrom () := factorThruImage (Loop.dFrom ()) (1 : R)

theorem boundaryWitness_coordinate : image.ι (Loop.dFrom ()) boundaryWitness = (2 : R) := by
  have h := congrArg (fun f : M ⟶ M => f (1 : R)) (image.fac (Loop.dFrom ()))
  change image.ι (Loop.dFrom ()) boundaryWitness = (2 : R) * 1 at h
  simpa only [mul_one] using h

theorem boundary_not_isZero : ¬IsZero (Loop.boundaryFrom ()) := by
  intro h
  have hι := congrArg (fun f : Loop.boundaryFrom () ⟶ M => f boundaryWitness)
    (h.eq_zero_of_src (image.ι (Loop.dFrom ())))
  change image.ι (Loop.dFrom ()) boundaryWitness = 0 at hι
  rw [boundaryWitness_coordinate] at hι
  exact (by decide : (2 : R) ≠ 0) hι

/-- The nonidentity automorphism has identity outgoing-image coordinates. -/
theorem boundary_three_identity : boundaryFromMap (loopEnd Unit (3 : R)) () = 𝟙 _ := by
  apply (cancel_epi (factorThruImage (Loop.dFrom ()))).1
  rw [factor_boundaryFromMap, Category.comp_id]
  apply (cancel_mono (image.ι (Loop.dFrom ()))).1
  rw [Category.assoc, image.fac, image.fac]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 : R) * ((3 : R) * x) = (2 : R) * x
  fin_cases x <;> decide

/-- Multiplication by two is nonzero on terms and zero on the outgoing image. -/
theorem boundary_two_zero : boundaryFromMap (loopEnd Unit (2 : R)) () = 0 := by
  apply (cancel_epi (factorThruImage (Loop.dFrom ()))).1
  rw [factor_boundaryFromMap, comp_zero]
  apply (cancel_mono (image.ι (Loop.dFrom ()))).1
  rw [Category.assoc, image.fac, zero_comp]
  exact two_square

/-- The kernel coordinate calculation uses the actual cycle inclusion. -/
theorem cycles_three_identity : cyclesMap (loopEnd Unit (3 : R)) () = 𝟙 _ := by
  apply (cancel_mono (Loop.iCycles ())).1
  rw [cyclesMap_i, Category.id_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (3 : R) * (Loop.iCycles () z) = Loop.iCycles () z
  have h := congrArg (fun f : Loop.cycles () ⟶ M => f z) (Loop.iCycles_d () ())
  change (2 : R) * (Loop.iCycles () z) = 0 at h
  exact three_on_two_kernel _ h

example : (boundaryFromIso loopIsoThree ()).hom = 𝟙 _ := boundary_three_identity

/-- The higher-index-universe loop still has the genuine nonzero differential. -/
example :
    (loopComplex (ULift.{2} Unit)).dFrom (ULift.up ()) (1 : R) = (2 : R) := by
  change (2 : R) * 1 = 2
  norm_num

example :
    (outgoingBoundaryFunctor (ModuleCat R) (ComplexShape.refl (ULift.{2} Unit))
      (ULift.up ())).Additive := inferInstance

theorem loop_exact (j : Unit) : Loop.ExactAt j := by
  rw [HomologicalComplex.exactAt_iff, ShortComplex.moduleCat_exact_iff_range_eq_ker]
  change LinearMap.range (scalar (2 : R)).hom = LinearMap.ker (scalar (2 : R)).hom
  exact two_range_kernel

def zeroLoop : HomologicalComplex (ModuleCat R) loopShape where
  X _ := ModuleCat.of R PUnit
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

def toZeroLoop : Loop ⟶ zeroLoop := 0

theorem zeroLoop_exact (j : Unit) : zeroLoop.ExactAt j :=
  HomologicalComplex.ExactAt.of_isZero (ModuleCat.isZero_of_subsingleton _)

/-- This is a genuine quasi-isomorphism, earned from both actual complexes' exactness. -/
theorem toZeroLoop_quasiIso : QuasiIso toZeroLoop := by
  apply (HomologicalComplex.quasiIso_iff toZeroLoop).2
  intro j
  exact (HomologicalComplex.quasiIsoAt_iff_exactAt toZeroLoop j (loop_exact j)).2
    (zeroLoop_exact j)

theorem zeroLoop_boundary_isZero : IsZero (zeroLoop.boundaryFrom ()) :=
  IsZero.of_epi (factorThruImage (zeroLoop.dFrom ())) (ModuleCat.isZero_of_subsingleton _)

/-- The quasi-isomorphism does not induce an isomorphism of the nonzero outgoing images. -/
theorem toZeroLoop_boundary_not_isIso : ¬IsIso (boundaryFromMap toZeroLoop ()) := by
  intro h
  letI := h
  exact boundary_not_isZero (zeroLoop_boundary_isZero.of_iso
    (asIso (boundaryFromMap toZeroLoop ())))

section Doubling

abbrev doubleR := ModuleCat.doubleFunctor R
abbrev DoubleLoop := (doubleR.mapHomologicalComplex loopShape).obj Loop

def loopDiagonal : Loop ⟶ DoubleLoop :=
  ((Functor.mapHomologicalComplexIdIso (ModuleCat R) loopShape).app Loop).inv ≫
    (NatTrans.mapHomologicalComplex (ModuleCat.doubleDiagonal R) loopShape).app Loop

def loopFold : DoubleLoop ⟶ Loop :=
  (NatTrans.mapHomologicalComplex (ModuleCat.doubleFold R) loopShape).app Loop ≫
    ((Functor.mapHomologicalComplexIdIso (ModuleCat R) loopShape).app Loop).hom

@[simp] theorem loopDiagonal_coordinate (j : Unit) (x : R) :
    loopDiagonal.f j x = (x, x) := rfl

@[simp] theorem loopFold_coordinate (j : Unit) (x : R × R) :
    loopFold.f j x = x.1 + x.2 := rfl

/-- The coefficient composition is independently preformed on the original terms. -/
theorem loopDiagonal_fold : loopDiagonal ≫ loopFold = loopEnd Unit (2 : R) := by
  ext j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x + x = (2 : R) * x
  ring

theorem DoubleLoop_differential (x : R × R) :
    DoubleLoop.dFrom () x = ((2 : R) * x.1, (2 : R) * x.2) := rfl

theorem diagonal_boundary_coordinate :
    image.ι (DoubleLoop.dFrom ()) (boundaryFromMap loopDiagonal () boundaryWitness) =
      ((2 : R), (2 : R)) := by
  have h := congrArg (fun f : Loop.boundaryFrom () ⟶ DoubleLoop.X () => f boundaryWitness)
    (boundaryFromMap_ι loopDiagonal ())
  change image.ι (DoubleLoop.dFrom ()) (boundaryFromMap loopDiagonal () boundaryWitness) =
    (image.ι (Loop.dFrom ()) boundaryWitness, image.ι (Loop.dFrom ()) boundaryWitness) at h
  simpa only [boundaryWitness_coordinate] using h

theorem doubled_coefficient_image_coordinate :
    image.ι (DoubleLoop.dFrom ())
        ((boundaryCoefficientIso doubleR Loop ()).hom (boundaryWitness, boundaryWitness)) =
      ((2 : R), (2 : R)) := by
  have h := congrArg
    (fun f : doubleR.obj (Loop.boundaryFrom ()) ⟶ DoubleLoop.X () =>
      f (boundaryWitness, boundaryWitness)) (boundaryCoefficientIso_hom_ι doubleR Loop ())
  change image.ι (DoubleLoop.dFrom ())
      ((boundaryCoefficientIso doubleR Loop ()).hom (boundaryWitness, boundaryWitness)) =
    (image.ι (Loop.dFrom ()) boundaryWitness, image.ι (Loop.dFrom ()) boundaryWitness) at h
  simpa only [boundaryWitness_coordinate] using h

/-- The raw diagonal map agrees with the earned coefficient isomorphism on a nonzero witness. -/
theorem diagonal_boundary_witness :
    boundaryFromMap loopDiagonal () boundaryWitness =
      (boundaryCoefficientIso doubleR Loop ()).hom (boundaryWitness, boundaryWitness) := by
  apply (ModuleCat.mono_iff_injective (image.ι (DoubleLoop.dFrom ()))).1 inferInstance
  rw [diagonal_boundary_coordinate, doubled_coefficient_image_coordinate]

theorem diagonal_fold_boundary_zero :
    boundaryFromMap loopDiagonal () ≫ boundaryFromMap loopFold () = 0 := by
  rw [← boundaryFromMap_comp, loopDiagonal_fold, boundary_two_zero]

/-- The chosen native kernel/cycle chart has the same actual doubling coordinates. -/
example (z : Loop.cycles ()) :
    DoubleLoop.iCycles () ((cycleCoefficientIso doubleR Loop ()).hom (z, z)) =
      (Loop.iCycles () z, Loop.iCycles () z) := by
  have h := congrArg
    (fun f : doubleR.obj (Loop.cycles ()) ⟶ DoubleLoop.X () => f (z, z))
    (cycleCoefficientIso_hom_iCycles doubleR Loop ())
  exact h

example :
    (outgoingCycleBoundaryMap
      ((doubleR.mapHomologicalComplex loopShape).map (loopEnd Unit (3 : R))) ()).τ₂
        ((1 : R), (3 : R)) = ((3 : R), (1 : R)) := by
  change ((3 : R) * 1, (3 : R) * 3) = (3, 1)
  decide

end Doubling

end BoundaryImageLoopClients

end
