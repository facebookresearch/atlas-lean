/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.GradedCoefficientActions

/-!
# Transport of graded cohomology endomorphisms and coefficients

Actual isomorphisms of complexes induce graded hom equivalences and
endomorphism ring equivalences. The same transport preserves source-first
composition and both full graded coefficient actions, and composes with
successive isomorphisms.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe g v u r

namespace CochainComplex.HomComplex.CohomologyClass

variable {ι : Type g} [AddCommMonoid ι] [DecidableEq ι]
  {C : Type u} [Category.{v} C] [Preadditive C] (degree : ι →+ ℤ)
  {K K' K'' L L' L'' M M' : CochainComplex C ℤ}

@[simp]
theorem totalPrecomp_id (x : Total degree K L) : totalPrecomp degree (𝟙 K) x = x :=
  id_totalComp degree x

@[simp]
theorem totalPostcomp_id (x : Total degree K L) : totalPostcomp degree (𝟙 L) x = x :=
  totalComp_id degree x

/-- Successive actual source maps compose contravariantly. -/
theorem totalPrecomp_comp (f : K ⟶ L) (g : L ⟶ M) (x : Total degree M K') :
    totalPrecomp degree f (totalPrecomp degree g x) = totalPrecomp degree (f ≫ g) x := by
  change totalComp degree (totalOfHom degree f) (totalComp degree (totalOfHom degree g) x) = _
  rw [← totalComp_assoc, totalOfHom_comp]
  rfl

/-- Successive actual target maps compose covariantly. -/
theorem totalPostcomp_comp (x : Total degree K L) (f : L ⟶ M) (g : M ⟶ K') :
    totalPostcomp degree g (totalPostcomp degree f x) = totalPostcomp degree (f ≫ g) x := by
  change totalComp degree (totalComp degree x (totalOfHom degree f)) (totalOfHom degree g) = _
  rw [totalComp_assoc, totalOfHom_comp]
  rfl

/-- Actual source and target maps commute before any endomorphism transport. -/
theorem totalPrecomp_postcomp (f : K' ⟶ K) (g : L ⟶ L') (x : Total degree K L) :
    totalPrecomp degree f (totalPostcomp degree g x) =
      totalPostcomp degree g (totalPrecomp degree f x) :=
  (totalComp_assoc degree (totalOfHom degree f) x (totalOfHom degree g)).symm

/-- Transport along actual endpoint isomorphisms, retaining every homogeneous component. -/
def gradedHomIso (e : K ≅ K') (f : L ≅ L') : Total degree K L ≃+ Total degree K' L' where
  toFun x := totalPostcomp degree f.hom (totalPrecomp degree e.inv x)
  invFun x := totalPostcomp degree f.inv (totalPrecomp degree e.hom x)
  left_inv x := by
    rw [totalPrecomp_postcomp, totalPrecomp_comp, e.hom_inv_id, totalPrecomp_id,
      totalPostcomp_comp, f.hom_inv_id, totalPostcomp_id]
  right_inv x := by
    rw [totalPrecomp_postcomp, totalPrecomp_comp, e.inv_hom_id, totalPrecomp_id,
      totalPostcomp_comp, f.inv_hom_id, totalPostcomp_id]
  map_add' x y := by rw [map_add, map_add]

@[simp]
theorem gradedHomIso_apply (e : K ≅ K') (f : L ≅ L') (x : Total degree K L) :
    gradedHomIso degree e f x = totalPostcomp degree f.hom (totalPrecomp degree e.inv x) := rfl

@[simp]
theorem gradedHomIso_include (e : K ≅ K') (f : L ≅ L') {i : ι} (x : Grade degree K L i) :
    gradedHomIso degree e f («include» degree x) =
      «include» degree ((x.precomp e.inv).postcomp f.hom) := by
  rw [gradedHomIso_apply, totalPrecomp_include, totalPostcomp_include]

/-- Transport preserves actual source-first total composition. -/
theorem gradedHomIso_comp (e : K ≅ K') (f : L ≅ L') (g : M ≅ M')
    (x : Total degree K L) (y : Total degree L M) :
    gradedHomIso degree e g (totalComp degree x y) =
      totalComp degree (gradedHomIso degree e f x) (gradedHomIso degree f g y) := by
  simp only [gradedHomIso_apply]
  rw [← totalComp_postcomp, totalComp_middle, totalPrecomp_comp, f.hom_inv_id,
    totalPrecomp_id, ← totalComp_precomp]

/-- An actual complex isomorphism gives an ordinary graded endomorphism ring equivalence. -/
def gradedEndIso (e : K ≅ K') : GradedEnd degree K ≃+* GradedEnd degree K' :=
  { gradedHomIso degree e e with
    map_mul' x y := by
      rw [gradedEnd_mul, gradedEnd_mul]
      exact gradedHomIso_comp degree e e e y x }

@[simp]
theorem gradedEndIso_apply (e : K ≅ K') (x : GradedEnd degree K) :
    gradedEndIso degree e x = gradedHomIso degree e e x := rfl

/-- The transported target coefficient ring acts on the transported hom group. -/
theorem gradedHomIso_targetAction (e : K ≅ K') (f : L ≅ L')
    (r : GradedEnd degree L) (x : Total degree K L) :
    gradedHomIso degree e f (targetAction degree K L r x) =
      targetAction degree K' L' (gradedEndIso degree f r) (gradedHomIso degree e f x) :=
  gradedHomIso_comp degree e f f x r

/-- The transported source coefficient ring acts on the transported hom group. -/
theorem gradedHomIso_sourceAction (e : K ≅ K') (f : L ≅ L')
    (r : (GradedEnd degree K)ᵐᵒᵖ) (x : Total degree K L) :
    gradedHomIso degree e f (sourceAction degree K L r x) =
      sourceAction degree K' L' (MulOpposite.op (gradedEndIso degree e r.unop))
        (gradedHomIso degree e f x) := gradedHomIso_comp degree e e f r.unop x

@[simp]
theorem gradedHomIso_refl (x : Total degree K L) :
    gradedHomIso degree (Iso.refl K) (Iso.refl L) x = x := by
  simp only [gradedHomIso_apply, Iso.refl_inv, Iso.refl_hom, totalPrecomp_id, totalPostcomp_id]

/-- Graded transport satisfies the actual isomorphism cocycle law. -/
theorem gradedHomIso_trans (e : K ≅ K') (e' : K' ≅ K'') (f : L ≅ L') (f' : L' ≅ L'')
    (x : Total degree K L) :
    gradedHomIso degree e' f' (gradedHomIso degree e f x) =
      gradedHomIso degree (e.trans e') (f.trans f') x := by
  simp only [gradedHomIso_apply, Iso.trans_inv, Iso.trans_hom]
  rw [totalPrecomp_postcomp, totalPrecomp_comp, totalPostcomp_comp]

theorem gradedEndIso_trans (e : K ≅ K') (e' : K' ≅ K'') (x : GradedEnd degree K) :
    gradedEndIso degree e' (gradedEndIso degree e x) = gradedEndIso degree (e.trans e') x :=
  gradedHomIso_trans degree e e' e e' x

section Scalar

variable {R : Type r} [Ring R] [Linear R C]

/-- Actual isomorphism transport respects the original scalar ring. -/
theorem gradedHomIso_smul (e : K ≅ K') (f : L ≅ L') (r : R) (x : Total degree K L) :
    gradedHomIso degree e f (r • x) = r • gradedHomIso degree e f x := by
  change totalComp degree (totalComp degree (totalOfHom degree e.inv) (r • x))
      (totalOfHom degree f.hom) = _
  rw [totalComp_smul, smul_totalComp]
  rfl

/-- The same endpoint transport is linear over every original scalar ring. -/
def gradedHomLinearIso (e : K ≅ K') (f : L ≅ L') : Total degree K L ≃ₗ[R] Total degree K' L' :=
  { gradedHomIso degree e f with map_smul' := gradedHomIso_smul degree e f }

end Scalar
end CochainComplex.HomComplex.CohomologyClass
