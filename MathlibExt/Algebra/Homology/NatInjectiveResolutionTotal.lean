/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NatOppositeTotal
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# An injective resolution as a native Nat product-total model

Start with a native injective resolution I of X. Put the terms of its opposite
complex in inner degree zero using the existing componentwise-single functor.
The native total in the opposite category, followed by unop, is isomorphic to
I.cocomplex. Composing I.ι with that computed isomorphism gives the actual
product-total augmentation.

Every diagonal cell is injective after unop, including the zero inner-positive
cells. The zero extension of the product total is therefore K-injective. No
upper bound on the nonzero terms of I.cocomplex is part of the construction.
-/

@[expose] public noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex₂

namespace CategoryTheory.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}
variable (I : InjectiveResolution X)

/-- The native opposite complex with the explicit homological Nat shape. -/
abbrev natProductModelDualComplex : ChainComplex Cᵒᵖ ℕ :=
  HomologicalComplex.opSymm (c := ComplexShape.down ℕ) I.cocomplex

/-- The existing componentwise-single bicomplex of the native opposite resolution. -/
abbrev natProductModelBicomplex :
    HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  singleMapBicomplexFunctorDownNat.obj I.natProductModelDualComplex

/-- Native single-total computation and the unop counit recover I.cocomplex. -/
abbrev natProductModelIso :
    natOppositeTotal I.natProductModelBicomplex ≅ I.cocomplex :=
  natOppositeTotalSingleIso I.natProductModelDualComplex ≪≫
    (HomologicalComplex.unopEquivalence C (ComplexShape.down ℕ)).counitIso.app I.cocomplex

/-- The actual resolution augmentation into its computed native product-total model. -/
abbrev natProductModelAugmentation :
    (CochainComplex.single₀ C).obj X ⟶ natOppositeTotal I.natProductModelBicomplex :=
  I.ι ≫ I.natProductModelIso.inv

/-- The computed product-total augmentation is a quasi-isomorphism. -/
theorem quasiIso_natProductModelAugmentation :
    QuasiIso I.natProductModelAugmentation := by
  dsimp only [natProductModelAugmentation]
  infer_instance

/-- Every cell of the actual componentwise-single resolution model is injective after unop. -/
theorem natProductModelBicomplex_cell_injective (p q : ℕ) :
    Injective (unop ((I.natProductModelBicomplex.X p).X q)) := by
  classical
  by_cases hq : q = 0
  · subst q
    let e : (I.natProductModelBicomplex.X p).X 0 ≅ I.natProductModelDualComplex.X p :=
      HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0
        (I.natProductModelDualComplex.X p)
    have h : Injective (unop (I.natProductModelDualComplex.X p)) := by
      change Injective (I.cocomplex.X p)
      exact I.injective p
    exact Injective.of_iso e.unop h
  · have hz : IsZero ((I.natProductModelBicomplex.X p).X q) := by
      change IsZero (((ChainComplex.single₀ Cᵒᵖ).obj
        (I.natProductModelDualComplex.X p)).X q)
      exact HomologicalComplex.isZero_single_obj_X
        (ComplexShape.down ℕ) 0 (I.natProductModelDualComplex.X p) q hq
    letI : Projective ((I.natProductModelBicomplex.X p).X q) := hz.projective
    infer_instance

/-- Finite diagonals of the native product-total model consist of injective objects. -/
theorem natProductModel_X_injective (n : ℕ) :
    Injective ((natOppositeTotal I.natProductModelBicomplex).X n) :=
  natOppositeTotal_X_injective I.natProductModelBicomplex n
    (fun pq => I.natProductModelBicomplex_cell_injective pq.val.1 pq.val.2)

/-- Zero extension of the actual product-total augmentation remains a quasi-isomorphism. -/
theorem quasiIso_natProductModelAugmentation_extend :
    QuasiIso (HomologicalComplex.extendMap I.natProductModelAugmentation
      ComplexShape.embeddingUpNat) :=
  (HomologicalComplex.quasiIso_extendMap_iff _ _).2 I.quasiIso_natProductModelAugmentation

/-- The native product-total resolution gives a bounded-below K-injective target. -/
theorem isKInjective_natProductModel_extend :
    ((natOppositeTotal I.natProductModelBicomplex).extend
      ComplexShape.embeddingUpNat).IsKInjective := by
  letI : ∀ p q : ℕ, Injective (unop ((I.natProductModelBicomplex.X p).X q)) :=
    fun p q => I.natProductModelBicomplex_cell_injective p q
  exact isKInjective_natOppositeTotal_extend I.natProductModelBicomplex

variable (X) in
/-- A native injective resolution supplies an actual Nat product-total K-injective model. -/
theorem exists_natProductModel [HasInjectiveResolution X] :
    ∃ (B : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ))
      (a : (CochainComplex.single₀ C).obj X ⟶ natOppositeTotal B),
      QuasiIso a ∧
        QuasiIso (HomologicalComplex.extendMap a ComplexShape.embeddingUpNat) ∧
          ((natOppositeTotal B).extend ComplexShape.embeddingUpNat).IsKInjective := by
  let J : InjectiveResolution X := Classical.choice (HasInjectiveResolution.out (Z := X))
  exact ⟨J.natProductModelBicomplex, J.natProductModelAugmentation,
    J.quasiIso_natProductModelAugmentation, J.quasiIso_natProductModelAugmentation_extend,
    J.isKInjective_natProductModel_extend⟩

end CategoryTheory.InjectiveResolution

end

