/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.GradedCoefficientActions

/-!
# Transport of native graded Ext rings and coefficients

Actual object isomorphisms transport native total Ext, self-Ext rings,
and both graded coefficient actions. All products are the existing
native Ext products. No projective or injective replacement is needed.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe w v u r

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X X' X'' Y Y' Y'' Z Z' : C}

/-- An actual source map induces native total Ext precomposition. -/
def totalPrecomp (f : X' ⟶ X) : Total X Y →+ Total X' Y := totalCompHom (totalOfHom f)

/-- An actual target map induces native total Ext postcomposition. -/
def totalPostcomp (g : Y ⟶ Y') : Total X Y →+ Total X Y' := totalCompHom.flip (totalOfHom g)

@[simp]
theorem totalPrecomp_include (f : X' ⟶ X) {n : ℕ} (x : Ext.{w} X Y n) :
    totalPrecomp f («include» x) = «include» ((mk₀ f).comp x (zero_add n)) := by
  simpa only [zero_add] using totalComp_include (mk₀ f) x

@[simp]
theorem totalPostcomp_include (g : Y ⟶ Y') {n : ℕ} (x : Ext.{w} X Y n) :
    totalPostcomp g («include» x) = «include» (x.comp (mk₀ g) (add_zero n)) := by
  simpa only [add_zero] using totalComp_include x (mk₀ g)

@[simp]
theorem totalPrecomp_id (x : Total X Y) : totalPrecomp (𝟙 X) x = x := id_totalComp x

@[simp]
theorem totalPostcomp_id (x : Total X Y) : totalPostcomp (𝟙 Y) x = x := totalComp_id x

theorem totalPrecomp_comp (f : X' ⟶ X) (g : X'' ⟶ X') (x : Total X Y) :
    totalPrecomp g (totalPrecomp f x) = totalPrecomp (g ≫ f) x := by
  change totalComp (totalOfHom g) (totalComp (totalOfHom f) x) = _
  rw [← totalComp_assoc, totalOfHom_comp]
  rfl

theorem totalPostcomp_comp (x : Total X Y) (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    totalPostcomp g (totalPostcomp f x) = totalPostcomp (f ≫ g) x := by
  change totalComp (totalComp x (totalOfHom f)) (totalOfHom g) = _
  rw [totalComp_assoc, totalOfHom_comp]
  rfl

theorem totalPrecomp_postcomp (f : X' ⟶ X) (g : Y ⟶ Y') (x : Total X Y) :
    totalPrecomp f (totalPostcomp g x) = totalPostcomp g (totalPrecomp f x) :=
  (totalComp_assoc (totalOfHom f) x (totalOfHom g)).symm

theorem totalComp_precomp (f : X' ⟶ X) (x : Total X Y) (y : Total Y Z) :
    totalPrecomp f (totalComp x y) = totalComp (totalPrecomp f x) y :=
  (totalComp_assoc (totalOfHom f) x y).symm

theorem totalComp_postcomp (x : Total X Y) (y : Total Y Z) (f : Z ⟶ Z') :
    totalPostcomp f (totalComp x y) = totalComp x (totalPostcomp f y) :=
  totalComp_assoc x y (totalOfHom f)

theorem totalComp_middle (x : Total X Y) (f : Y ⟶ Y') (y : Total Y' Z) :
    totalComp (totalPostcomp f x) y = totalComp x (totalPrecomp f y) :=
  totalComp_assoc x (totalOfHom f) y

/-- Native total Ext transport along actual source and target isomorphisms. -/
def gradedHomIso (e : X ≅ X') (f : Y ≅ Y') : Total X Y ≃+ Total X' Y' where
  toFun x := totalPostcomp f.hom (totalPrecomp e.inv x)
  invFun x := totalPostcomp f.inv (totalPrecomp e.hom x)
  left_inv x := by
    rw [totalPrecomp_postcomp, totalPrecomp_comp, e.hom_inv_id, totalPrecomp_id,
      totalPostcomp_comp, f.hom_inv_id, totalPostcomp_id]
  right_inv x := by
    rw [totalPrecomp_postcomp, totalPrecomp_comp, e.inv_hom_id, totalPrecomp_id,
      totalPostcomp_comp, f.inv_hom_id, totalPostcomp_id]
  map_add' x y := by rw [map_add, map_add]

@[simp]
theorem gradedHomIso_apply (e : X ≅ X') (f : Y ≅ Y') (x : Total X Y) :
    gradedHomIso e f x = totalPostcomp f.hom (totalPrecomp e.inv x) := rfl

@[simp]
theorem gradedHomIso_include (e : X ≅ X') (f : Y ≅ Y') {n : ℕ} (x : Ext.{w} X Y n) :
    gradedHomIso e f («include» x) =
      «include» (((mk₀ e.inv).comp x (zero_add n)).comp (mk₀ f.hom) (add_zero n)) := by
  rw [gradedHomIso_apply, totalPrecomp_include, totalPostcomp_include]

/-- Native isomorphism transport preserves the native total product. -/
theorem gradedHomIso_comp (e : X ≅ X') (f : Y ≅ Y') (g : Z ≅ Z')
    (x : Total X Y) (y : Total Y Z) :
    gradedHomIso e g (totalComp x y) = totalComp (gradedHomIso e f x) (gradedHomIso f g y) := by
  simp only [gradedHomIso_apply]
  rw [← totalComp_postcomp, totalComp_middle, totalPrecomp_comp, f.hom_inv_id,
    totalPrecomp_id, ← totalComp_precomp]

/-- Actual object isomorphisms induce native graded self-Ext ring equivalences. -/
def gradedEndIso (e : X ≅ X') : GradedEnd X ≃+* GradedEnd X' :=
  { gradedHomIso e e with
    map_mul' x y := by rw [gradedEnd_mul, gradedEnd_mul]; exact gradedHomIso_comp e e e y x }

theorem gradedHomIso_targetAction (e : X ≅ X') (f : Y ≅ Y')
    (r : GradedEnd Y) (x : Total X Y) :
    gradedHomIso e f (targetAction X Y r x) =
      targetAction X' Y' (gradedEndIso f r) (gradedHomIso e f x) := gradedHomIso_comp e f f x r

theorem gradedHomIso_sourceAction (e : X ≅ X') (f : Y ≅ Y')
    (r : (GradedEnd X)ᵐᵒᵖ) (x : Total X Y) :
    gradedHomIso e f (sourceAction X Y r x) =
      sourceAction X' Y' (MulOpposite.op (gradedEndIso e r.unop)) (gradedHomIso e f x) :=
  gradedHomIso_comp e e f r.unop x

@[simp]
theorem gradedHomIso_refl (x : Total X Y) : gradedHomIso (Iso.refl X) (Iso.refl Y) x = x := by
  simp only [gradedHomIso_apply, Iso.refl_inv, Iso.refl_hom, totalPrecomp_id, totalPostcomp_id]

/-- Native transport satisfies the actual object-isomorphism cocycle law. -/
theorem gradedHomIso_trans (e : X ≅ X') (e' : X' ≅ X'') (f : Y ≅ Y') (f' : Y' ≅ Y'')
    (x : Total X Y) :
    gradedHomIso e' f' (gradedHomIso e f x) = gradedHomIso (e.trans e') (f.trans f') x := by
  simp only [gradedHomIso_apply, Iso.trans_inv, Iso.trans_hom]
  rw [totalPrecomp_postcomp, totalPrecomp_comp, totalPostcomp_comp]

theorem gradedEndIso_trans (e : X ≅ X') (e' : X' ≅ X'') (x : GradedEnd X) :
    gradedEndIso e' (gradedEndIso e x) = gradedEndIso (e.trans e') x :=
  gradedHomIso_trans e e' e e' x

section Scalar

variable {R : Type r} [Ring R] [Linear R C]

theorem gradedHomIso_smul (e : X ≅ X') (f : Y ≅ Y') (r : R) (x : Total X Y) :
    gradedHomIso e f (r • x) = r • gradedHomIso e f x := by
  change totalComp (totalComp (totalOfHom e.inv) (r • x)) (totalOfHom f.hom) = _
  rw [totalComp_smul, smul_totalComp]
  rfl

/-- The same native transport is linear over every original scalar ring. -/
def gradedHomLinearIso (e : X ≅ X') (f : Y ≅ Y') : Total X Y ≃ₗ[R] Total X' Y' :=
  { gradedHomIso e f with map_smul' := gradedHomIso_smul e f }

end Scalar
end CategoryTheory.Abelian.Ext
