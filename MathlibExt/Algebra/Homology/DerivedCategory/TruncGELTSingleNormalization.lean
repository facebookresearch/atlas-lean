/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua

The singleton factorisation is the unchanged canonical construction from
AxiomMath/Stacks, revision ea58435651f8d008abd1b5ec5e534e75a56957bb,
StacksFrontier/Algebra/Homology/DerivedCategory/TruncGELTSingle.lean.
The reference repository licenses that source under Apache-2.0.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusVerticalTruncation

@[expose] public noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits

namespace DerivedCategory.Plus

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The inverse canonical singleton factorisation is normalized by the actual retained
cohomology comparison, rather than only by the existence of an isomorphism. -/
private theorem singletonInverse_homologyMap_normalization (n : ℤ) (K : Plus C) :
    (homologyFunctor C n).map
        ((truncGELTIsoHomologyFunctorCompSingleFunctor n).inv.app K) ≫
      (truncGELTCompHomologyFunctorIso n).hom.app K =
    (singleFunctorCompHomologyFunctorIso n).hom.app ((homologyFunctor C n).obj K) := by
  let R := homologyFunctor C n
  let S := singleFunctor C n
  let T := TStructure.t.truncGELT n (n + 1)
  let ε := singleFunctorCompHomologyFunctorIso (C := C) n
  let θ := truncGELTCompHomologyFunctorIso (C := C) n
  have hG : ∀ X : Plus C, S.essImage (T.obj X) := by
    intro X
    haveI : (T.obj X).IsLE n := by
      have h : TStructure.t.IsLE (T.obj X) (n + 1 - 1) := inferInstance
      simpa using h
    obtain ⟨A, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
      (Plus.ι.obj (T.obj X)) n
    exact ⟨A, ⟨Plus.ι.preimageIso e.symm⟩⟩
  let L := Functor.essImage.liftFunctor T S hG
  let e₁ : L ⋙ S ≅ T := Functor.essImage.liftFunctorCompIso T S hG
  let e₂ : L ≅ R :=
    L.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft L ε.symm ≪≫
      (Functor.associator L S R).symm ≪≫ Functor.isoWhiskerRight e₁ R ≪≫ θ
  have he₂ : e₂.hom.app K = ε.inv.app (L.obj K) ≫ R.map (e₁.hom.app K) ≫ θ.hom.app K := by
    change 𝟙 _ ≫ ε.inv.app (L.obj K) ≫ 𝟙 _ ≫ R.map (e₁.hom.app K) ≫ θ.hom.app K = _
    simp only [Category.id_comp]
  have hε : ε.hom.app (L.obj K) ≫ e₂.hom.app K = R.map (e₁.hom.app K) ≫ θ.hom.app K := by
    rw [he₂]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ (R.map (e₁.hom.app K) ≫ θ.hom.app K))
        (ε.app (L.obj K)).hom_inv_id).trans (Category.id_comp _))
  have hInv : (truncGELTIsoHomologyFunctorCompSingleFunctor n).inv.app K =
      S.map (e₂.inv.app K) ≫ e₁.hom.app K := rfl
  have hNat := ε.hom.naturality (e₂.inv.app K)
  calc
    _ = R.map (S.map (e₂.inv.app K) ≫ e₁.hom.app K) ≫ θ.hom.app K :=
      congrArg (fun f => R.map f ≫ θ.hom.app K) hInv
    _ = (R.map (S.map (e₂.inv.app K)) ≫ R.map (e₁.hom.app K)) ≫ θ.hom.app K :=
      congrArg (fun f => f ≫ θ.hom.app K) (R.map_comp _ _)
    _ = R.map (S.map (e₂.inv.app K)) ≫ (R.map (e₁.hom.app K) ≫ θ.hom.app K) :=
      Category.assoc _ _ _
    _ = R.map (S.map (e₂.inv.app K)) ≫ (ε.hom.app (L.obj K) ≫ e₂.hom.app K) :=
      congrArg (fun f => R.map (S.map (e₂.inv.app K)) ≫ f) hε.symm
    _ = (R.map (S.map (e₂.inv.app K)) ≫ ε.hom.app (L.obj K)) ≫ e₂.hom.app K :=
      (Category.assoc _ _ _).symm
    _ = (ε.hom.app (R.obj K) ≫ e₂.inv.app K) ≫ e₂.hom.app K :=
      congrArg (fun f => f ≫ e₂.hom.app K) hNat
    _ = ε.hom.app (R.obj K) ≫ (e₂.inv.app K ≫ e₂.hom.app K) := Category.assoc _ _ _
    _ = _ := (congrArg (fun f => ε.hom.app (R.obj K) ≫ f)
      (e₂.app K).inv_hom_id).trans (Category.comp_id _)

/-- On retained cohomology, the actual single-cohomology inclusion is exactly the
original lower-truncation projection after the canonical single-object identification. -/
theorem homologyToTruncGE_homologyMap_eq (n : ℤ) (K : Plus C) :
    (homologyFunctor C n).map ((homologyToTruncGE (C := C) n).app K) =
      (singleFunctorCompHomologyFunctorIso n).hom.app ((homologyFunctor C n).obj K) ≫
        (homologyFunctor C n).map ((TStructure.t.truncGEπ n).app K) := by
  let R := homologyFunctor C n
  let L := TStructure.t.truncLT (n + 1)
  let G := TStructure.t.truncGE n
  let u := (TStructure.t.truncLTι (n + 1)).app K
  let eGE := truncGECompHomologyFunctorIso (C := C) n n le_rfl
  let θ := truncGELTCompHomologyFunctorIso (C := C) n
  have hGE : eGE.hom.app K = R.map ((TStructure.t.truncGEπ n).app K) := by
    change 𝟙 _ ≫ R.map ((TStructure.t.truncGEπ n).app K) = _
    exact Category.id_comp _
  have hθ : θ.hom.app K = eGE.inv.app (L.obj K) ≫ R.map u := by
    change 𝟙 _ ≫ eGE.inv.app (L.obj K) ≫ (R.map u ≫ 𝟙 _) = _
    simp only [Category.id_comp, Category.comp_id]
  have hNat := eGE.hom.naturality u
  have hProj : θ.hom.app K ≫ R.map ((TStructure.t.truncGEπ n).app K) = R.map (G.map u) := by
    calc
      _ = (eGE.inv.app (L.obj K) ≫ R.map u) ≫ eGE.hom.app K := by rw [hθ, hGE]
      _ = eGE.inv.app (L.obj K) ≫ (R.map u ≫ eGE.hom.app K) := Category.assoc _ _ _
      _ = eGE.inv.app (L.obj K) ≫ (eGE.hom.app (L.obj K) ≫ R.map (G.map u)) :=
        congrArg (fun f => eGE.inv.app (L.obj K) ≫ f) hNat
      _ = (eGE.inv.app (L.obj K) ≫ eGE.hom.app (L.obj K)) ≫ R.map (G.map u) :=
        (Category.assoc _ _ _).symm
      _ = _ := (congrArg (fun f => f ≫ R.map (G.map u))
        (eGE.app (L.obj K)).inv_hom_id).trans (Category.id_comp _)
  rw [homologyToTruncGE_app, R.map_comp]
  calc
    _ = R.map ((truncGELTIsoHomologyFunctorCompSingleFunctor n).inv.app K) ≫
        (θ.hom.app K ≫ R.map ((TStructure.t.truncGEπ n).app K)) :=
      congrArg (fun f =>
        R.map ((truncGELTIsoHomologyFunctorCompSingleFunctor n).inv.app K) ≫ f) hProj.symm
    _ = (R.map ((truncGELTIsoHomologyFunctorCompSingleFunctor n).inv.app K) ≫
        θ.hom.app K) ≫ R.map ((TStructure.t.truncGEπ n).app K) :=
      (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun f => f ≫ R.map ((TStructure.t.truncGEπ n).app K))
      (singletonInverse_homologyMap_normalization n K)

end DerivedCategory.Plus
