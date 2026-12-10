/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.QuasiIsoCoefficientTransport

/-!
# Graded endomorphism and coefficient transport by quasi-isomorphisms

The homogeneous coefficient equivalences extend by native direct sums.
Actual compositions, source and target homotopies, and endpoint identities
give their coherence laws. K-projective quasi-isomorphisms induce ordinary
graded End ring equivalences. Source-ring actions are transported even
when coefficient complexes are nonprojective; the target-ring comparison
uses K-projectivity only when its own inverse is required.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe g v u r

namespace CochainComplex.HomComplex.CohomologyClass

variable {ι : Type g} [AddCommMonoid ι] [DecidableEq ι]
  {C : Type u} [Category.{v} C] [Abelian C] (degree : ι →+ ℤ)
  {K K' K'' L L' L'' M M' : CochainComplex C ℤ}
  [K.IsKProjective] [K'.IsKProjective]

/-- Native direct sums of actual source/coefficient quasi-isomorphism equivalences. -/
def gradedCoefficientEquivOfQuasiIso (f : K ⟶ K') [QuasiIso f]
    (g : L ⟶ L') [QuasiIso g] : Total degree K L ≃+ Total degree K' L' :=
  AddEquiv.ofBijective
    (DirectSum.map fun i => (coefficientEquivOfQuasiIso f g (degree i)).toAddMonoidHom)
    ⟨(DirectSum.map_injective _).2 fun i => (coefficientEquivOfQuasiIso f g (degree i)).injective,
      (DirectSum.map_surjective _).2 fun i =>
        (coefficientEquivOfQuasiIso f g (degree i)).surjective⟩

@[simp]
theorem gradedCoefficientEquivOfQuasiIso_include (f : K ⟶ K') [QuasiIso f]
    (g : L ⟶ L') [QuasiIso g] {i : ι} (x : Grade degree K L i) :
    gradedCoefficientEquivOfQuasiIso degree f g («include» degree x) =
      «include» degree (coefficientEquivOfQuasiIso f g (degree i) x) := DirectSum.map_of _ i x

/-- Actual quasi-isomorphism transport preserves total source-first composition. -/
theorem gradedCoefficientEquivOfQuasiIso_comp [L.IsKProjective] [L'.IsKProjective]
    (f : K ⟶ K') (g : L ⟶ L') [QuasiIso f] [QuasiIso g]
    (t : M ⟶ M') [QuasiIso t] (x : Total degree K L) (y : Total degree L M) :
    gradedCoefficientEquivOfQuasiIso degree f t (totalComp degree x y) =
      totalComp degree (gradedCoefficientEquivOfQuasiIso degree f g x)
        (gradedCoefficientEquivOfQuasiIso degree g t y) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [zero_totalComp, map_zero]
  | of i x =>
    induction y using DirectSum.induction_on with
    | zero => simp only [totalComp_zero, map_zero]
    | of j y =>
      rw [totalComp_include, gradedCoefficientEquivOfQuasiIso_include,
        coefficientEquivOfQuasiIso_comp, gradedCoefficientEquivOfQuasiIso_include,
        gradedCoefficientEquivOfQuasiIso_include, totalComp_include]
    | add y z hy hz => simp only [totalComp_add, map_add, hy, hz]
  | add x z hx hz => simp only [add_totalComp, map_add, hx, hz]

/-- An actual K-projective quasi-isomorphism induces an ordinary graded End ring equivalence. -/
def gradedEndEquivOfQuasiIso (f : K ⟶ K') [QuasiIso f] :
    GradedEnd degree K ≃+* GradedEnd degree K' :=
  { gradedCoefficientEquivOfQuasiIso degree f f with
    map_mul' x y := by
      rw [gradedEnd_mul, gradedEnd_mul]
      exact gradedCoefficientEquivOfQuasiIso_comp degree f f f y x }

@[simp]
theorem gradedEndEquivOfQuasiIso_include (f : K ⟶ K') [QuasiIso f] {i : ι}
    (x : Grade degree K K i) : gradedEndEquivOfQuasiIso degree f («include» degree x) =
      «include» degree (coefficientEquivOfQuasiIso f f (degree i) x) :=
  gradedCoefficientEquivOfQuasiIso_include degree f f x

/-- Source actions are transported without assuming projectivity of the coefficients. -/
theorem gradedCoefficientEquivOfQuasiIso_sourceAction (f : K ⟶ K') [QuasiIso f]
    (g : L ⟶ L') [QuasiIso g] (r : (GradedEnd degree K)ᵐᵒᵖ) (x : Total degree K L) :
    gradedCoefficientEquivOfQuasiIso degree f g (sourceAction degree K L r x) =
      sourceAction degree K' L' (MulOpposite.op (gradedEndEquivOfQuasiIso degree f r.unop))
        (gradedCoefficientEquivOfQuasiIso degree f g x) :=
  gradedCoefficientEquivOfQuasiIso_comp degree f f g r.unop x

/-- Target actions use the actual inverse only of the target's own quasi-isomorphism. -/
theorem gradedCoefficientEquivOfQuasiIso_targetAction [L.IsKProjective] [L'.IsKProjective]
    (f : K ⟶ K') [QuasiIso f] (g : L ⟶ L') [QuasiIso g]
    (r : GradedEnd degree L) (x : Total degree K L) :
    gradedCoefficientEquivOfQuasiIso degree f g (targetAction degree K L r x) =
      targetAction degree K' L' (gradedEndEquivOfQuasiIso degree g r)
        (gradedCoefficientEquivOfQuasiIso degree f g x) :=
  gradedCoefficientEquivOfQuasiIso_comp degree f g g x r

@[simp]
theorem gradedCoefficientEquivOfQuasiIso_id (x : Total degree K L) :
    gradedCoefficientEquivOfQuasiIso degree (𝟙 K) (𝟙 L) x = x := by
  induction x using DirectSum.induction_on with
  | zero => exact map_zero _
  | of i x => rw [gradedCoefficientEquivOfQuasiIso_include, coefficientEquivOfQuasiIso_id]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Both endpoint changes satisfy the actual quasi-isomorphism composition law. -/
theorem gradedCoefficientEquivOfQuasiIso_comp_maps [K''.IsKProjective]
    (f : K ⟶ K') (f' : K' ⟶ K'') [QuasiIso f] [QuasiIso f']
    (g : L ⟶ L') (g' : L' ⟶ L'') [QuasiIso g] [QuasiIso g'] (x : Total degree K L) :
    gradedCoefficientEquivOfQuasiIso degree f' g'
        (gradedCoefficientEquivOfQuasiIso degree f g x) =
      gradedCoefficientEquivOfQuasiIso degree (f ≫ f') (g ≫ g') x := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of i x =>
    rw [gradedCoefficientEquivOfQuasiIso_include, gradedCoefficientEquivOfQuasiIso_include,
      gradedCoefficientEquivOfQuasiIso_include, coefficientEquivOfQuasiIso_comp_maps]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem gradedEndEquivOfQuasiIso_comp_maps [K''.IsKProjective]
    (f : K ⟶ K') (g : K' ⟶ K'') [QuasiIso f] [QuasiIso g] (x : GradedEnd degree K) :
    gradedEndEquivOfQuasiIso degree g (gradedEndEquivOfQuasiIso degree f x) =
      gradedEndEquivOfQuasiIso degree (f ≫ g) x :=
  gradedCoefficientEquivOfQuasiIso_comp_maps degree f g f g x

/-- Actual source homotopies identify total coefficient transports. -/
theorem gradedCoefficientEquivOfQuasiIso_source_homotopy
    {f f' : K ⟶ K'} [QuasiIso f] [QuasiIso f'] (h : Homotopy f f')
    (g : L ⟶ L') [QuasiIso g] (x : Total degree K L) :
    gradedCoefficientEquivOfQuasiIso degree f g x =
      gradedCoefficientEquivOfQuasiIso degree f' g x := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of i x =>
    rw [gradedCoefficientEquivOfQuasiIso_include, gradedCoefficientEquivOfQuasiIso_include]
    simp only [coefficientEquivOfQuasiIso_apply, sourceEquivOfQuasiIso_homotopy h]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Actual target homotopies identify total transports for arbitrary coefficient complexes. -/
theorem gradedCoefficientEquivOfQuasiIso_target_homotopy
    (f : K ⟶ K') [QuasiIso f] {g g' : L ⟶ L'} [QuasiIso g] [QuasiIso g']
    (h : Homotopy g g') (x : Total degree K L) :
    gradedCoefficientEquivOfQuasiIso degree f g x =
      gradedCoefficientEquivOfQuasiIso degree f g' x := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of i x =>
    rw [gradedCoefficientEquivOfQuasiIso_include, gradedCoefficientEquivOfQuasiIso_include]
    simp only [coefficientEquivOfQuasiIso_apply, postcomp, mk_ofHom_eq_of_homotopy h]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Actual complex isomorphisms agree with the existing graded isomorphism transport. -/
theorem gradedCoefficientEquivOfQuasiIso_iso (e : K ≅ K') (f : L ≅ L')
    (x : Total degree K L) :
    gradedCoefficientEquivOfQuasiIso degree e.hom f.hom x = gradedHomIso degree e f x := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of i x =>
    rw [gradedCoefficientEquivOfQuasiIso_include, gradedHomIso_include]
    simp only [coefficientEquivOfQuasiIso_apply, sourceEquivOfQuasiIso_apply, inverseClass_iso]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Negative source transport preserves the actual negative on every finite sum. -/
theorem gradedCoefficientEquivOfQuasiIso_neg_source (f : K ⟶ K') [QuasiIso f]
    (g : L ⟶ L') [QuasiIso g] (x : Total degree K L) :
    gradedCoefficientEquivOfQuasiIso degree (-f) g x =
      -gradedCoefficientEquivOfQuasiIso degree f g x := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero, neg_zero]
  | of i x =>
    rw [gradedCoefficientEquivOfQuasiIso_include, coefficientEquivOfQuasiIso_neg_source,
      gradedCoefficientEquivOfQuasiIso_include, map_neg]
  | add x y hx hy => simp only [map_add, hx, hy, neg_add]

section Scalar

variable {R : Type r} [Ring R] [Linear R C]

theorem gradedCoefficientEquivOfQuasiIso_smul (f : K ⟶ K') [QuasiIso f]
    (g : L ⟶ L') [QuasiIso g] (r : R) (x : Total degree K L) :
    gradedCoefficientEquivOfQuasiIso degree f g (r • x) =
      r • gradedCoefficientEquivOfQuasiIso degree f g x := by
  induction x using DirectSum.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | of i x =>
    rw [← DirectSum.of_smul, gradedCoefficientEquivOfQuasiIso_include,
      coefficientEquivOfQuasiIso_smul, gradedCoefficientEquivOfQuasiIso_include,
      DirectSum.of_smul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- The same total coefficient transport is linear over every original scalar ring. -/
def gradedCoefficientLinearEquivOfQuasiIso (f : K ⟶ K') [QuasiIso f]
    (g : L ⟶ L') [QuasiIso g] : Total degree K L ≃ₗ[R] Total degree K' L' :=
  { gradedCoefficientEquivOfQuasiIso degree f g with
    map_smul' := gradedCoefficientEquivOfQuasiIso_smul degree f g }

end Scalar
end CochainComplex.HomComplex.CohomologyClass
