/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.GradedCoefficientActions
public import MathlibExt.CategoryTheory.Abelian.Ext.GradedTransport
public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveCocycleNaturality

/-!
# Graded projective endomorphism models for native Ext

The actual target-resolution augmentation gives a cohomology equivalence
because the source resolution is K-projective. The published projective
cocycle comparison proves that this equivalence preserves composition.
Thus the nonnegative graded endomorphism ring is the native self-Ext ring,
and the source and target coefficient actions agree under that equivalence.
No replacement-existence or product-comparison premise is added.
-/

@[expose] public section
noncomputable section

open CategoryTheory CochainComplex HomComplex Abelian

universe w v u r

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X X' Y Y' Z : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)

/-- Actual augmentation and the native projective comparison give the homogeneous equivalence. -/
def gradedClassEquiv (n : ℕ) :
    CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ) ≃+ Ext.{w} X Y n :=
  (CohomologyClass.postcompEquivOfQuasiIso Q.π' (n : ℤ)).trans
    P.extAddEquivCohomologyClass.symm

@[simp]
theorem gradedClassEquiv_apply (n : ℕ)
    (x : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    P.gradedClassEquiv Q n x = P.fromCohomologyClass (x.postcomp Q.π') := rfl

/-- Actual homogeneous composition is native Ext.comp under the augmentation equivalence. -/
theorem gradedClassEquiv_comp (S : ProjectiveResolution Z) {a b c : ℕ}
    (x : CohomologyClass P.cochainComplex Q.cochainComplex (a : ℤ))
    (y : CohomologyClass Q.cochainComplex S.cochainComplex (b : ℤ)) (h : a + b = c) :
    P.gradedClassEquiv S c (x.comp y (by omega)) =
      (P.gradedClassEquiv Q a x).comp (Q.gradedClassEquiv S b y) h := by
  rw [gradedClassEquiv_apply, CohomologyClass.comp_postcomp, fromCohomologyClass_comp]
  rfl

/-- The actual identity class maps to the native degree-zero identity. -/
@[simp]
theorem gradedClassEquiv_id :
    P.gradedClassEquiv P 0 (CohomologyClass.mk (Cocycle.ofHom (𝟙 P.cochainComplex))) =
      Ext.mk₀ (𝟙 X) := by
  obtain ⟨y, hy⟩ := (P.gradedClassEquiv P 0).surjective (Ext.mk₀ (𝟙 X))
  have h := P.gradedClassEquiv_comp P P
    (CohomologyClass.mk (Cocycle.ofHom (𝟙 P.cochainComplex))) y rfl
  have hunit : (CohomologyClass.mk (Cocycle.ofHom (𝟙 P.cochainComplex))).comp y rfl = y :=
    CohomologyClass.precomp_id y
  rw [hunit, hy, Ext.comp_mk₀_id] at h
  exact h.symm

/-- Actual source-resolution maps induce the native object source action. -/
theorem gradedClassEquiv_precomp {P' : ProjectiveResolution X'} {f : X' ⟶ X}
    (α : Hom P' P f) (n : ℕ)
    (x : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    P'.gradedClassEquiv Q n (x.precomp α.hom') =
      (Ext.mk₀ f).comp (P.gradedClassEquiv Q n x) (zero_add n) := by
  rw [gradedClassEquiv_apply, CohomologyClass.postcomp_precomp,
    fromCohomologyClass_precomp_resolution]
  rfl

/-- Actual target-resolution maps induce the native object target action. -/
theorem gradedClassEquiv_postcomp {Q' : ProjectiveResolution Y'} {g : Y ⟶ Y'}
    (β : Hom Q Q' g) (n : ℕ)
    (x : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    P.gradedClassEquiv Q' n (x.postcomp β.hom') =
      (P.gradedClassEquiv Q n x).comp (Ext.mk₀ g) (add_zero n) := by
  rw [gradedClassEquiv_apply, CohomologyClass.postcomp_postcomp, β.hom'_comp_π',
    ← CohomologyClass.postcomp_postcomp, fromCohomologyClass_postcomp]
  rfl

/-- Finite sums of actual projective cohomology classes identify with native total Ext. -/
def gradedHomEquiv :
    CohomologyClass.Total Int.ofNatHom.toAddMonoidHom
      P.cochainComplex Q.cochainComplex ≃+ Ext.Total X Y :=
  AddEquiv.ofBijective
    (DirectSum.map fun n => (P.gradedClassEquiv Q n).toAddMonoidHom)
    ⟨(DirectSum.map_injective _).2 fun n => (P.gradedClassEquiv Q n).injective,
      (DirectSum.map_surjective _).2 fun n => (P.gradedClassEquiv Q n).surjective⟩

@[simp]
theorem gradedHomEquiv_include {n : ℕ}
    (x : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    P.gradedHomEquiv Q (CohomologyClass.«include» Int.ofNatHom.toAddMonoidHom x) =
      Ext.«include» (P.gradedClassEquiv Q n x) := DirectSum.map_of _ n x

/-- The finite-sum equivalence preserves actual source-first composition. -/
theorem gradedHomEquiv_comp (S : ProjectiveResolution Z)
    (x : CohomologyClass.Total Int.ofNatHom.toAddMonoidHom P.cochainComplex Q.cochainComplex)
    (y : CohomologyClass.Total Int.ofNatHom.toAddMonoidHom Q.cochainComplex S.cochainComplex) :
    P.gradedHomEquiv S (CohomologyClass.totalComp Int.ofNatHom.toAddMonoidHom x y) =
      Ext.totalComp (P.gradedHomEquiv Q x) (Q.gradedHomEquiv S y) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [CohomologyClass.zero_totalComp, map_zero, Ext.zero_totalComp]
  | of a x =>
    induction y using DirectSum.induction_on with
    | zero => simp only [CohomologyClass.totalComp_zero, map_zero, Ext.totalComp_zero]
    | of b y =>
      rw [CohomologyClass.totalComp_include, gradedHomEquiv_include,
        gradedClassEquiv_comp, gradedHomEquiv_include, gradedHomEquiv_include,
        Ext.totalComp_include]
    | add y z hy hz => simp only [CohomologyClass.totalComp_add, map_add, hy, hz, Ext.totalComp_add]
  | add x z hx hz => simp only [CohomologyClass.add_totalComp, map_add, hx, hz, Ext.add_totalComp]

/-- The actual nonnegative cohomology endomorphism model is the native graded self-Ext ring. -/
def gradedEndEquiv : CohomologyClass.PositiveEnd P.cochainComplex ≃+* Ext.GradedEnd X :=
  { P.gradedHomEquiv P with
    map_mul' x y := by
      rw [CohomologyClass.gradedEnd_mul, Ext.gradedEnd_mul]
      exact P.gradedHomEquiv_comp P P y x }

@[simp]
theorem gradedEndEquiv_include {n : ℕ}
    (x : CohomologyClass P.cochainComplex P.cochainComplex (n : ℤ)) :
    P.gradedEndEquiv (CohomologyClass.«include» Int.ofNatHom.toAddMonoidHom x) =
      Ext.«include» (P.gradedClassEquiv P n x) := P.gradedHomEquiv_include P x

/-- The native Ext graded target action is the actual cohomology target action. -/
theorem gradedHomEquiv_targetAction
    (r : CohomologyClass.PositiveEnd Q.cochainComplex)
    (x : CohomologyClass.Total Int.ofNatHom.toAddMonoidHom P.cochainComplex Q.cochainComplex) :
    P.gradedHomEquiv Q (CohomologyClass.targetAction Int.ofNatHom.toAddMonoidHom _ _ r x) =
      Ext.targetAction X Y (Q.gradedEndEquiv r) (P.gradedHomEquiv Q x) :=
  P.gradedHomEquiv_comp Q Q x r

/-- The native Ext graded source action is the actual cohomology source action. -/
theorem gradedHomEquiv_sourceAction
    (r : (CohomologyClass.PositiveEnd P.cochainComplex)ᵐᵒᵖ)
    (x : CohomologyClass.Total Int.ofNatHom.toAddMonoidHom P.cochainComplex Q.cochainComplex) :
    P.gradedHomEquiv Q (CohomologyClass.sourceAction Int.ofNatHom.toAddMonoidHom _ _ r x) =
      Ext.sourceAction X Y (MulOpposite.op (P.gradedEndEquiv r.unop)) (P.gradedHomEquiv Q x) :=
  P.gradedHomEquiv_comp P Q r.unop x

/-- Actual lifts of endpoint isomorphisms agree with native graded Ext transport. -/
theorem gradedHomEquiv_endpointIso (e : X ≅ X') (f : Y ≅ Y')
    {P' : ProjectiveResolution X'} {Q' : ProjectiveResolution Y'}
    (α : Hom P' P e.inv) (β : Hom Q Q' f.hom)
    (x : CohomologyClass.Total Int.ofNatHom.toAddMonoidHom
      P.cochainComplex Q.cochainComplex) :
    P'.gradedHomEquiv Q'
      (CohomologyClass.totalPostcomp Int.ofNatHom.toAddMonoidHom β.hom'
        (CohomologyClass.totalPrecomp Int.ofNatHom.toAddMonoidHom α.hom' x)) =
      Ext.gradedHomIso e f (P.gradedHomEquiv Q x) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of n x =>
    rw [CohomologyClass.totalPrecomp_include, CohomologyClass.totalPostcomp_include,
      gradedHomEquiv_include, gradedClassEquiv_postcomp, gradedClassEquiv_precomp,
      gradedHomEquiv_include, Ext.gradedHomIso_include]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Changing an actual resolution is a ring equivalence through the same native Ext ring. -/
def gradedEndModelChange (P' : ProjectiveResolution X) :
    CohomologyClass.PositiveEnd P.cochainComplex ≃+*
      CohomologyClass.PositiveEnd P'.cochainComplex := P.gradedEndEquiv.trans P'.gradedEndEquiv.symm

@[simp]
theorem gradedEndModelChange_native (P' : ProjectiveResolution X)
    (x : CohomologyClass.PositiveEnd P.cochainComplex) :
    P'.gradedEndEquiv (P.gradedEndModelChange P' x) = P.gradedEndEquiv x :=
  P'.gradedEndEquiv.apply_symm_apply _

@[simp]
theorem gradedEndModelChange_self (x : CohomologyClass.PositiveEnd P.cochainComplex) :
    P.gradedEndModelChange P x = x := P.gradedEndEquiv.symm_apply_apply x

/-- Resolution changes satisfy the cocycle law as actual ring equivalences. -/
theorem gradedEndModelChange_trans (P' P'' : ProjectiveResolution X)
    (x : CohomologyClass.PositiveEnd P.cochainComplex) :
    P'.gradedEndModelChange P'' (P.gradedEndModelChange P' x) = P.gradedEndModelChange P'' x := by
  apply P''.gradedEndEquiv.injective
  rw [gradedEndModelChange_native, gradedEndModelChange_native, gradedEndModelChange_native]

/-- The two-variable projective hom model can be changed at both endpoints. -/
def gradedHomModelChange (P' : ProjectiveResolution X) (Q' : ProjectiveResolution Y) :
    CohomologyClass.Total Int.ofNatHom.toAddMonoidHom P.cochainComplex Q.cochainComplex ≃+
      CohomologyClass.Total Int.ofNatHom.toAddMonoidHom P'.cochainComplex Q'.cochainComplex :=
  (P.gradedHomEquiv Q).trans (P'.gradedHomEquiv Q').symm

/-- Both resolution changes preserve total products through their proved native comparison. -/
theorem gradedHomModelChange_comp (S : ProjectiveResolution Z)
    (P' : ProjectiveResolution X) (Q' : ProjectiveResolution Y) (S' : ProjectiveResolution Z)
    (x : CohomologyClass.Total Int.ofNatHom.toAddMonoidHom P.cochainComplex Q.cochainComplex)
    (y : CohomologyClass.Total Int.ofNatHom.toAddMonoidHom Q.cochainComplex S.cochainComplex) :
    P.gradedHomModelChange S P' S' (CohomologyClass.totalComp Int.ofNatHom.toAddMonoidHom x y) =
      CohomologyClass.totalComp Int.ofNatHom.toAddMonoidHom
        (P.gradedHomModelChange Q P' Q' x) (Q.gradedHomModelChange S Q' S' y) := by
  apply (P'.gradedHomEquiv S').injective
  simp only [gradedHomModelChange, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
    gradedHomEquiv_comp]

section Scalar

variable {R : Type r} [Ring R] [Linear R C]

theorem gradedClassEquiv_smul (n : ℕ) (r : R)
    (x : CohomologyClass P.cochainComplex Q.cochainComplex (n : ℤ)) :
    P.gradedClassEquiv Q n (r • x) = r • P.gradedClassEquiv Q n x := by
  change P.extEquivCohomologyClass.symm ((r • x).postcomp Q.π') =
    r • P.extEquivCohomologyClass.symm (x.postcomp Q.π')
  rw [CohomologyClass.postcomp, CohomologyClass.smul_comp,
    extEquivCohomologyClass_symm_smul]

theorem gradedHomEquiv_smul (r : R)
    (x : CohomologyClass.Total Int.ofNatHom.toAddMonoidHom P.cochainComplex Q.cochainComplex) :
    P.gradedHomEquiv Q (r • x) = r • P.gradedHomEquiv Q x := by
  induction x using DirectSum.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | of n x =>
    rw [← DirectSum.of_smul, gradedHomEquiv_include, gradedClassEquiv_smul,
      gradedHomEquiv_include, DirectSum.of_smul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- The same actual graded hom equivalence is linear over every original scalar ring. -/
def gradedHomLinearEquiv :
    CohomologyClass.Total Int.ofNatHom.toAddMonoidHom
      P.cochainComplex Q.cochainComplex ≃ₗ[R] Ext.Total X Y :=
  { P.gradedHomEquiv Q with map_smul' := P.gradedHomEquiv_smul Q }

end Scalar
end CategoryTheory.ProjectiveResolution
