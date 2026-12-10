/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.QuasiIsoGradedTransport

/-!
# Actual homotopy inverses and cohomology transport

The native K-projective quasi-isomorphism criterion supplies an actual
homotopy equivalence whose forward map is the specified map. Its inverse
represents the inverse class constructed by cohomology postcomposition.
Thus the abstract cohomology and graded coefficient equivalences are
computed by actual complex maps, and all choices of actual inverse give
the same classes. The coefficient complexes remain arbitrary.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe g v u

namespace CochainComplex.HomComplex.CohomologyClass

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K K' L L' : CochainComplex C ℤ} [K.IsKProjective] [K'.IsKProjective]

/-- Native K-projectivity supplies an actual homotopy equivalence with specified forward map. -/
def actualHomotopyEquivOfQuasiIso (f : K ⟶ K') [QuasiIso f] : HomotopyEquiv K K' :=
  let h := (CochainComplex.IsKProjective.quasiIso_iff f).1 (inferInstance : QuasiIso f)
  let e : HomotopyEquiv K K' := Classical.choose h
  e.copy (Homotopy.ofEq (Classical.choose_spec h))

@[simp]
theorem actualHomotopyEquivOfQuasiIso_hom (f : K ⟶ K') [QuasiIso f] :
    (actualHomotopyEquivOfQuasiIso f).hom = f := rfl

/-- The actual inverse has its source inverse homotopy. -/
def actualQuasiIsoHomInvHomotopy (f : K ⟶ K') [QuasiIso f] :
    Homotopy (f ≫ (actualHomotopyEquivOfQuasiIso f).inv) (𝟙 K) :=
  (actualHomotopyEquivOfQuasiIso f).homotopyHomInvId

/-- The actual inverse has its target inverse homotopy. -/
def actualQuasiIsoInvHomHomotopy (f : K ⟶ K') [QuasiIso f] :
    Homotopy ((actualHomotopyEquivOfQuasiIso f).inv ≫ f) (𝟙 K') :=
  (actualHomotopyEquivOfQuasiIso f).homotopyInvHomId

/-- Every supplied actual right homotopy inverse represents the constructed inverse class. -/
theorem inverseClass_eq_of_actual_inverse (f : K ⟶ K') [QuasiIso f] (g : K' ⟶ K)
    (h : Homotopy (g ≫ f) (𝟙 K')) :
    inverseClassOfQuasiIso f = mk (Cocycle.ofHom g) := by
  symm
  apply inverseClass_unique f
  change (mk (Cocycle.ofHom g)).comp (mk (Cocycle.ofHom f)) (add_zero 0) = _
  rw [ofHom_comp]
  exact mk_ofHom_eq_of_homotopy h

/-- The actual native homotopy inverse is the constructed cohomology inverse. -/
theorem inverseClass_eq_actualHomotopyInverse (f : K ⟶ K') [QuasiIso f] :
    inverseClassOfQuasiIso f = mk (Cocycle.ofHom (actualHomotopyEquivOfQuasiIso f).inv) :=
  inverseClass_eq_of_actual_inverse f _ (actualQuasiIsoInvHomHomotopy f)

/-- Source transport is actual precomposition by the native homotopy inverse. -/
theorem sourceEquivOfQuasiIso_actual_inverse (f : K ⟶ K') [QuasiIso f] (n : ℤ)
    (x : CohomologyClass K L n) :
    sourceEquivOfQuasiIso f n x = x.precomp (actualHomotopyEquivOfQuasiIso f).inv := by
  rw [sourceEquivOfQuasiIso_apply, inverseClass_eq_actualHomotopyInverse]
  rfl

/-- Coefficient transport is actual inverse precomposition followed by the given target map. -/
theorem coefficientEquivOfQuasiIso_actual_inverse (f : K ⟶ K') [QuasiIso f]
    (g : L ⟶ L') [QuasiIso g] (n : ℤ) (x : CohomologyClass K L n) :
    coefficientEquivOfQuasiIso f g n x =
      (x.precomp (actualHomotopyEquivOfQuasiIso f).inv).postcomp g := by
  rw [coefficientEquivOfQuasiIso_apply, sourceEquivOfQuasiIso_actual_inverse]

/-- All actual right inverse choices compute identical source-transport classes. -/
theorem sourceTransport_actual_inverse_independent (f : K ⟶ K') [QuasiIso f]
    (g g' : K' ⟶ K) (h : Homotopy (g ≫ f) (𝟙 K')) (h' : Homotopy (g' ≫ f) (𝟙 K'))
    (n : ℤ) (x : CohomologyClass K L n) : x.precomp g = x.precomp g' := by
  change (mk (Cocycle.ofHom g)).comp x (zero_add n) =
    (mk (Cocycle.ofHom g')).comp x (zero_add n)
  rw [← inverseClass_eq_of_actual_inverse f g h, ← inverseClass_eq_of_actual_inverse f g' h']

variable {ι : Type g} [AddCommMonoid ι] [DecidableEq ι] (degree : ι →+ ℤ)

/-- The total graded equivalence is computed by actual source and target complex maps. -/
theorem gradedCoefficientEquivOfQuasiIso_actual_inverse (f : K ⟶ K') [QuasiIso f]
    (g : L ⟶ L') [QuasiIso g] (x : Total degree K L) :
    gradedCoefficientEquivOfQuasiIso degree f g x =
      totalPostcomp degree g (totalPrecomp degree (actualHomotopyEquivOfQuasiIso f).inv x) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of i x =>
    rw [gradedCoefficientEquivOfQuasiIso_include, coefficientEquivOfQuasiIso_actual_inverse,
      totalPrecomp_include, totalPostcomp_include]
  | add x y hx hy => simp only [map_add, hx, hy]

end CochainComplex.HomComplex.CohomologyClass
