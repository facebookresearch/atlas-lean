/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Algebra.Homology.Opposite
public import MathlibExt.Algebra.Homology.ChainToCochainHomology
public import Mathlib.CategoryTheory.Localization.Equivalence
public import Mathlib.CategoryTheory.Localization.Opposite

/-!
# Opposite derived categories and cohomological bound reflection

Let C be abelian. Degree-negating cochain reflection gives
Cochain(C,ℤ)ᵒᵖ ≃ Cochain(Cᵒᵖ,ℤ), with degree-n homology
canonically op(H^{−n}(K)). It preserves quasi-isomorphisms in both
directions.

For independently chosen derived categories, localization gives
D(C)ᵒᵖ ≃ D(Cᵒᵖ). The forward and inverse localization comparisons
retain the reflected cochain representatives. A derived object has
cohomology vanishing above n exactly when its reflection has
cohomology vanishing below −n.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w w'

namespace DerivedCategory.Opposite

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- Over an abelian category `C`, degree-negating cochain reflection gives
`H^n(R_op(K)) ≅ op(H^{-n}(K))` for any cochain complex `K` and `n : ℤ`. -/
def cochainHomologyIso (K : CochainComplex C ℤ) (n : ℤ) :
    ((CochainComplex.opEquivalence C).functor.obj (op K)).homology n ≅ op (K.homology (-n)) :=
  HomologicalComplex.chainToCochainHomologyIso K.op n ≪≫ K.homologyOp (-n)

/-- Over an abelian category `C`, a cochain map is a quasi-isomorphism if and only if
its degree-negating opposite reflection is a quasi-isomorphism. -/
theorem cochain_map_quasiIso_iff {X Y : (CochainComplex C ℤ)ᵒᵖ} (f : X ⟶ Y) :
    QuasiIso ((CochainComplex.opEquivalence C).functor.map f) ↔ QuasiIso f.unop :=
  (HomologicalComplex.quasiIso_cochainComplexEquivalence_map_iff
    ((HomologicalComplex.opFunctor C (ComplexShape.up ℤ)).map f)).trans
      (HomologicalComplex.quasiIso_opFunctor_map_iff f.unop)

/-- Over an abelian category `C`, inverse degree reflection takes a quasi-isomorphism
of `Cᵒᵖ`-cochain complexes to a quasi-isomorphism of `C`-cochain complexes. -/
theorem cochain_inverse_map_quasiIso {X Y : CochainComplex Cᵒᵖ ℤ} (f : X ⟶ Y)
    (hf : QuasiIso f) : QuasiIso (((CochainComplex.opEquivalence C).inverse.map f).unop) := by
  let E := CochainComplex.opEquivalence C
  let _ : QuasiIso f := hf
  have h : QuasiIso (E.functor.map (E.inverse.map f)) := by
    apply (quasiIso_iff_comp_right _ (E.counitIso.hom.app Y)).1
    have hNat : E.functor.map (E.inverse.map f) ≫ E.counitIso.hom.app Y =
        E.counitIso.hom.app X ≫ f := by
      simpa only [Functor.comp_map, Functor.id_map] using E.counitIso.hom.naturality f
    rw [hNat]
    infer_instance
  exact (cochain_map_quasiIso_iff C (E.inverse.map f)).1 h

/-- Over an abelian category `C`, cochain reflection takes upper term bound `n`
to lower term bound `-n`. -/
theorem _root_.CochainComplex.isStrictlyGE_opEquivalence_obj
    (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyLE n] :
    CochainComplex.IsStrictlyGE ((CochainComplex.opEquivalence C).functor.obj (op K)) (-n) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  change IsZero (op (K.X (-i)))
  have hlt : i < -n := by simpa using hi
  have hn : n < -i := by simpa only [neg_neg] using (neg_lt_neg hlt)
  exact (K.isZero_of_isStrictlyLE n (-i) hn).op

/-- Over an abelian category `C`, inverse cochain reflection takes lower term bound `-n`
to upper term bound `n`. -/
theorem _root_.CochainComplex.isStrictlyLE_opEquivalence_inverse_obj
    (K : CochainComplex Cᵒᵖ ℤ) (n : ℤ) [K.IsStrictlyGE (-n)] :
    CochainComplex.IsStrictlyLE (unop ((CochainComplex.opEquivalence C).inverse.obj K)) n := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  change IsZero (unop (K.X (-i)))
  have hlt : n < i := by simpa using hi
  exact (K.isZero_of_isStrictlyGE (-n) (-i) (neg_lt_neg hlt)).unop

variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} Cᵒᵖ]

omit [HasDerivedCategory.{w} C] in
/-- For an abelian category `C` with a chosen derived category of `Cᵒᵖ`, localization
sends reflected quasi-isomorphisms of `C`-complexes to isomorphisms. -/
theorem forward_inverts :
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).op.IsInvertedBy
      ((CochainComplex.opEquivalence C).functor ⋙ DerivedCategory.Q (C := Cᵒᵖ)) := by
  intro X Y f hf
  let _ : QuasiIso ((CochainComplex.opEquivalence C).functor.map f) :=
    (cochain_map_quasiIso_iff C f).2 hf
  change IsIso (DerivedCategory.Q.map ((CochainComplex.opEquivalence C).functor.map f))
  infer_instance

omit [HasDerivedCategory.{w'} Cᵒᵖ] in
/-- For an abelian category `C` with a chosen derived category of `C`, opposite localization
sends inverse reflections of quasi-isomorphisms of `Cᵒᵖ`-complexes to isomorphisms. -/
theorem inverse_inverts :
    (HomologicalComplex.quasiIso Cᵒᵖ (ComplexShape.up ℤ)).IsInvertedBy
      ((CochainComplex.opEquivalence C).inverse ⋙ (Functor.op (DerivedCategory.Q (C := C)))) := by
  intro X Y f hf
  let _ : QuasiIso (((CochainComplex.opEquivalence C).inverse.map f).unop) :=
    cochain_inverse_map_quasiIso C f hf
  change IsIso ((DerivedCategory.Q.map (((CochainComplex.opEquivalence C).inverse.map f).unop)).op)
  infer_instance

/-- For abelian `C` with chosen derived categories of `C` and `Cᵒᵖ`, the functor
`Φ : D(C)ᵒᵖ ⥤ D(Cᵒᵖ)` obtained by localizing degree-negating cochain reflection. -/
def forward : (DerivedCategory C)ᵒᵖ ⥤ DerivedCategory Cᵒᵖ :=
  Localization.lift ((CochainComplex.opEquivalence C).functor ⋙ DerivedCategory.Q (C := Cᵒᵖ))
    (forward_inverts C) (Functor.op (DerivedCategory.Q (C := C)))

/-- For abelian `C` with chosen derived categories of `C` and `Cᵒᵖ`, the functor
`Ψ : D(Cᵒᵖ) ⥤ D(C)ᵒᵖ` obtained by localizing inverse cochain reflection. -/
def backward : DerivedCategory Cᵒᵖ ⥤ (DerivedCategory C)ᵒᵖ :=
  Localization.lift
    ((CochainComplex.opEquivalence C).inverse ⋙ (Functor.op (DerivedCategory.Q (C := C))))
    (inverse_inverts C) (DerivedCategory.Q (C := Cᵒᵖ))

/-- For abelian `C` with chosen derived categories of `C` and `Cᵒᵖ`, the comparison
`Φ(Q_C(K)ᵒᵖ) ≅ Q_{Cᵒᵖ}(R_op(K))` identifies derived reflection with localization
of the reflected representative. -/
def forwardFac : (Functor.op (DerivedCategory.Q (C := C))) ⋙ forward C ≅
    (CochainComplex.opEquivalence C).functor ⋙ DerivedCategory.Q (C := Cᵒᵖ) :=
  Localization.fac ((CochainComplex.opEquivalence C).functor ⋙ DerivedCategory.Q (C := Cᵒᵖ))
    (forward_inverts C) (Functor.op (DerivedCategory.Q (C := C)))

/-- For abelian `C` with chosen derived categories of `C` and `Cᵒᵖ`, the comparison
for `Ψ` identifies `Ψ(Q_{Cᵒᵖ}(L))` with opposite localization of the inverse-reflected complex. -/
def backwardFac : DerivedCategory.Q (C := Cᵒᵖ) ⋙ backward C ≅
    (CochainComplex.opEquivalence C).inverse ⋙ (Functor.op (DerivedCategory.Q (C := C))) :=
  Localization.fac
    ((CochainComplex.opEquivalence C).inverse ⋙ (Functor.op (DerivedCategory.Q (C := C))))
    (inverse_inverts C) (DerivedCategory.Q (C := Cᵒᵖ))

/-- For abelian `C` with chosen derived categories of `C` and `Cᵒᵖ`, the forward functor
with `Φ ∘ Q_Cᵒᵖ ≅ Q_{Cᵒᵖ} ∘ R_op` is the localization lift of cochain reflection. -/
instance forward_lifting :
    Localization.Lifting (Functor.op (DerivedCategory.Q (C := C)))
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).op
      ((CochainComplex.opEquivalence C).functor ⋙ DerivedCategory.Q (C := Cᵒᵖ)) (forward C) :=
  ⟨forwardFac C⟩

/-- For abelian `C` with chosen derived categories of `C` and `Cᵒᵖ`, the backward functor
`Ψ` is the localization lift of inverse cochain reflection. -/
instance backward_lifting :
    Localization.Lifting (DerivedCategory.Q (C := Cᵒᵖ))
      (HomologicalComplex.quasiIso Cᵒᵖ (ComplexShape.up ℤ))
      ((CochainComplex.opEquivalence C).inverse ⋙ (Functor.op (DerivedCategory.Q (C := C))))
      (backward C) :=
  ⟨backwardFac C⟩

/-- For abelian `C` with independently chosen derived categories of `C` and `Cᵒᵖ`,
the equivalence `D(C)ᵒᵖ ≌ D(Cᵒᵖ)` induced by degree-negating cochain reflection. -/
def equivalence : (DerivedCategory C)ᵒᵖ ≌ DerivedCategory Cᵒᵖ := by
  let α : ((CochainComplex.opEquivalence C).functor ⋙ DerivedCategory.Q (C := Cᵒᵖ)) ⋙ backward C ≅
      (Functor.op (DerivedCategory.Q (C := C))) :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (CochainComplex.opEquivalence C).functor (backwardFac C) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (CochainComplex.opEquivalence C).unitIso.symm
        (Functor.op (DerivedCategory.Q (C := C))) ≪≫ Functor.leftUnitor _
  let β :
      ((CochainComplex.opEquivalence C).inverse ⋙ (Functor.op (DerivedCategory.Q (C := C)))) ⋙
        forward C ≅
      DerivedCategory.Q (C := Cᵒᵖ) :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (CochainComplex.opEquivalence C).inverse (forwardFac C) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (CochainComplex.opEquivalence C).counitIso
        (DerivedCategory.Q (C := Cᵒᵖ)) ≪≫ Functor.leftUnitor _
  exact Localization.equivalence
    (Functor.op (DerivedCategory.Q (C := C))) (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).op
    (DerivedCategory.Q (C := Cᵒᵖ)) (HomologicalComplex.quasiIso Cᵒᵖ (ComplexShape.up ℤ))
    ((CochainComplex.opEquivalence C).functor ⋙ DerivedCategory.Q (C := Cᵒᵖ)) (forward C)
    ((CochainComplex.opEquivalence C).inverse ⋙ (Functor.op (DerivedCategory.Q (C := C))))
    (backward C) α β

/-- For abelian `C` with chosen derived categories of `C` and `Cᵒᵖ`, the forward functor
of the opposite equivalence is the localized cochain-reflection functor `Φ`. -/
theorem equivalence_functor_eq : (equivalence C).functor = forward C := rfl

/-- For abelian `C` with chosen derived categories of `C` and `Cᵒᵖ`, the inverse functor
of the opposite equivalence is the localized inverse-reflection functor `Ψ`. -/
theorem equivalence_inverse_eq : (equivalence C).inverse = backward C := rfl

/-- For abelian `C` with chosen derived categories of `C` and `Cᵒᵖ`, reflection sends
`X : D(C)` to the forward opposite equivalence applied to `op X`. -/
abbrev reflect (X : DerivedCategory C) : DerivedCategory Cᵒᵖ :=
  (equivalence C).functor.obj (op X)

/-- For abelian `C` with chosen derived categories of `C` and `Cᵒᵖ`, an object `Y : D(Cᵒᵖ)`
with cohomology zero below `-n` has inverse reflection with cohomology zero above `n`. -/
theorem inverse_isLE_of_isGE (Y : DerivedCategory Cᵒᵖ) (n : ℤ) (hY : Y.IsGE (-n)) :
    (unop ((equivalence C).inverse.obj Y)).IsLE n := by
  let _ : Y.IsGE (-n) := hY
  obtain ⟨K, hK, ⟨eK⟩⟩ := Y.exists_iso_Q_obj_of_isGE (-n)
  let _ : K.IsStrictlyGE (-n) := hK
  let _ : CochainComplex.IsStrictlyLE (unop ((CochainComplex.opEquivalence C).inverse.obj K)) n :=
    CochainComplex.isStrictlyLE_opEquivalence_inverse_obj C K n
  let e : (equivalence C).inverse.obj Y ≅
      op (DerivedCategory.Q.obj (unop ((CochainComplex.opEquivalence C).inverse.obj K))) :=
    by
      rw [equivalence_inverse_eq]
      refine (backward C).mapIso eK ≪≫ ?_
      simpa only [Functor.comp_obj, Functor.op_obj] using (backwardFac C).app K
  exact DerivedCategory.TStructure.t.isLE_of_iso e.unop n

/-- For abelian `C` with chosen derived categories of `C` and `Cᵒᵖ`, `X : D(C)` and `n : ℤ`,
cohomology of `X` vanishes above `n` if and only if cohomology of its reflection vanishes
below `-n`. -/
theorem isLE_iff_reflect_isGE (X : DerivedCategory C) (n : ℤ) :
    X.IsLE n ↔ (reflect C X).IsGE (-n) := by
  constructor
  · intro hX
    let _ : X.IsLE n := hX
    obtain ⟨K, hK, ⟨eK⟩⟩ := X.exists_iso_Q_obj_of_isLE n
    let _ : K.IsStrictlyLE n := hK
    let _ : CochainComplex.IsStrictlyGE
        ((CochainComplex.opEquivalence C).functor.obj (op K)) (-n) :=
      CochainComplex.isStrictlyGE_opEquivalence_obj C K n
    let e : reflect C X ≅
        DerivedCategory.Q.obj ((CochainComplex.opEquivalence C).functor.obj (op K)) := by
        change (equivalence C).functor.obj (op X) ≅ _
        rw [equivalence_functor_eq]
        refine ((forward C).mapIso eK.op).symm ≪≫ ?_
        simpa only [Functor.comp_obj, Functor.op_obj] using (forwardFac C).app (op K)
    exact DerivedCategory.TStructure.t.isGE_of_iso e.symm (-n)
  · intro hX
    let _ := inverse_isLE_of_isGE C (reflect C X) n hX
    let e : X ≅ unop ((equivalence C).inverse.obj (reflect C X)) :=
      ((equivalence C).unitIso.app (op X)).unop.symm
    exact DerivedCategory.TStructure.t.isLE_of_iso e.symm n

/-- For abelian `C` with chosen derived categories of `C` and `Cᵒᵖ`, localization commutes
with covariant opposite reflection of cochain complexes. -/
def QCompReflectionIso :
    DerivedCategory.Q (C := C) ⋙
        (CategoryTheory.opOp (DerivedCategory C) ⋙ (forward C).op) ≅
      (CategoryTheory.opOp (CochainComplex C ℤ) ⋙
        (CochainComplex.opEquivalence C).functor.op) ⋙ (DerivedCategory.Q (C := Cᵒᵖ)).op :=
  Functor.isoWhiskerLeft (CategoryTheory.opOp (CochainComplex C ℤ))
    (NatIso.op (forwardFac C)).symm

end DerivedCategory.Opposite

end
