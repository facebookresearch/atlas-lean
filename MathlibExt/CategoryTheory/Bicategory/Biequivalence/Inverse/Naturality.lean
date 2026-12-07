/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.Transport

/-!
# Naturality of chosen lifted inverse compositors

Both compositor squares are reflected through the actual local fully
faithful functors. Their cells are the specified inverse hom action and
chosen compositor lifts. No inverse pseudofunctor or desired square is
assumed; the source and target bicategories need not be strict.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.IsBiequivalence

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F : B ⥤ᵖ C}

/-- The prospective inverse compositor satisfies its left naturality law.
This is one oplax obligation proved before packaging any oplax functor. -/
theorem inversePrelaxMapCompIso_naturality_left (hF : F.IsBiequivalence)
    {c d k : C} {f f' : c ⟶ d} (η : f ⟶ f') (g : d ⟶ k) :
    (inversePrelax hF).map₂ (η ▷ g) ≫
        (inversePrelaxMapCompIso hF f' g).hom =
      (inversePrelaxMapCompIso hF f g).hom ≫
        (inversePrelax hF).map₂ η ▷ (inversePrelax hF).map g := by
  let G := inversePrelax hF
  -- Use the actual target hom-category; no category of pseudofunctors is needed.
  let targetHom : Type v₂ := F.obj (objPreimage hF c) ⟶ F.obj (objPreimage hF k)
  let targetCategory : Category.{w₂} targetHom := inferInstance
  let Wf := (homTransport hF c d).obj f
  let Wf' := (homTransport hF c d).obj f'
  let Wg := (homTransport hF d k).obj g
  let Wη := (homTransport hF c d).map η
  let κf := inversePrelaxMapIso hF f
  let κf' := inversePrelaxMapIso hF f'
  let κg := inversePrelaxMapIso hF g
  let κfg := inversePrelaxMapIso hF (f ≫ g)
  let κf'g := inversePrelaxMapIso hF (f' ≫ g)
  let Ωfg := homTransportMapCompIso hF f g
  let Ωf'g := homTransportMapCompIso hF f' g
  let Mfg := inversePrelaxMapCompImageIso hF f g
  let Mf'g := inversePrelaxMapCompImageIso hF f' g
  let Pfg := F.mapComp (G.map f) (G.map g)
  let Pf'g := F.mapComp (G.map f') (G.map g)
  -- Rearranged local-counit naturality at eta.
  have hκη : κf.inv ≫ F.map₂ (G.map₂ η) = Wη ≫ κf'.inv := by
    have hNat := inversePrelaxMapIso_naturality hF η
    change F.map₂ (G.map₂ η) ≫ κf'.hom = κf.hom ≫ Wη at hNat
    have hEq : F.map₂ (G.map₂ η) = (κf.hom ≫ Wη) ≫ κf'.inv :=
      (Iso.eq_comp_inv κf').2 hNat
    exact (Iso.inv_comp_eq κf).2
      (hEq.trans (Category.assoc κf.hom Wη κf'.inv))
  -- Original F compositor naturality in the left variable.
  have hFη :
      Pfg.inv ≫ F.map₂ (G.map₂ η ▷ G.map g) =
        (F.map₂ (G.map₂ η) ▷ F.map (G.map g)) ≫ Pf'g.inv := by
    have hNatF :=
      F.toOplax.mapComp_naturality_left (G.map₂ η) (G.map g)
    change
      F.map₂ (G.map₂ η ▷ G.map g) ≫ Pf'g.hom =
        Pfg.hom ≫
          (F.map₂ (G.map₂ η) ▷ F.map (G.map g)) at hNatF
    have hEq :
        F.map₂ (G.map₂ η ▷ G.map g) =
          (Pfg.hom ≫
              (F.map₂ (G.map₂ η) ▷ F.map (G.map g))) ≫ Pf'g.inv :=
      (Iso.eq_comp_inv Pf'g).2 hNatF
    exact (Iso.inv_comp_eq Pfg).2
      (hEq.trans
        (Category.assoc Pfg.hom
          (F.map₂ (G.map₂ η) ▷ F.map (G.map g)) Pf'g.inv))
  have hExchange :
      (F.map (G.map f) ◁ κg.inv) ≫
          (F.map₂ (G.map₂ η) ▷ F.map (G.map g)) =
        (F.map₂ (G.map₂ η) ▷ Wg) ≫
          (F.map (G.map f') ◁ κg.inv) :=
    Bicategory.whisker_exchange (F.map₂ (G.map₂ η)) κg.inv
  have hκWhisker :
      (κf.inv ▷ Wg) ≫ (F.map₂ (G.map₂ η) ▷ Wg) =
        (Wη ▷ Wg) ≫ (κf'.inv ▷ Wg) := by
    exact
      (Bicategory.comp_whiskerRight κf.inv
          (F.map₂ (G.map₂ η)) Wg).symm.trans
        ((congrArg (fun Γ => Γ ▷ Wg) hκη).trans
          (Bicategory.comp_whiskerRight Wη κf'.inv Wg))
  -- Pin the two checked prefix squares in the original hom-category of C.
  have hκComp :
      F.map₂ ((inversePrelax hF).map₂ (η ▷ g)) ≫
          (inversePrelaxMapIso hF (f' ≫ g)).hom =
        (inversePrelaxMapIso hF (f ≫ g)).hom ≫
          (homTransport hF c k).map (η ▷ g) :=
    inversePrelaxMapIso_naturality hF (η ▷ g)
  have hWComp :
      (homTransport hF c k).map (η ▷ g) ≫ Ωf'g.hom =
        Ωfg.hom ≫ (Wη ▷ Wg) :=
    homTransportMapCompIso_naturality_left hF η g
  have hPrefix :
      F.map₂ ((inversePrelax hF).map₂ (η ▷ g)) ≫
          κf'g.hom ≫ Ωf'g.hom =
        κfg.hom ≫ Ωfg.hom ≫ (Wη ▷ Wg) := by
    calc
      _ = (F.map₂ ((inversePrelax hF).map₂ (η ▷ g)) ≫
          κf'g.hom) ≫ Ωf'g.hom :=
        (Category.assoc
          (F.map₂ ((inversePrelax hF).map₂ (η ▷ g)))
          κf'g.hom Ωf'g.hom).symm
      _ = (κfg.hom ≫ (homTransport hF c k).map (η ▷ g)) ≫
          Ωf'g.hom :=
        congrArg (fun z => z ≫ Ωf'g.hom) hκComp
      _ = κfg.hom ≫
          ((homTransport hF c k).map (η ▷ g) ≫ Ωf'g.hom) :=
        Category.assoc _ _ _
      _ = κfg.hom ≫ (Ωfg.hom ≫ (Wη ▷ Wg)) :=
        congrArg (fun z => κfg.hom ≫ z) hWComp
      _ = _ := rfl
  -- Append the fixed suffix explicitly instead of dependent reassociation rewrites.
  have hLeft :
      F.map₂ (G.map₂ (η ▷ g)) ≫ Mf'g.hom =
        κfg.hom ≫ Ωfg.hom ≫ (Wη ▷ Wg) ≫
          (κf'.inv ▷ Wg) ≫ (F.map (G.map f') ◁ κg.inv) ≫ Pf'g.inv := by
    calc
      _ = F.map₂ (G.map₂ (η ▷ g)) ≫
          (κf'g.hom ≫ Ωf'g.hom ≫
            (κf'.inv ▷ Wg) ≫
            (F.map (G.map f') ◁ κg.inv) ≫ Pf'g.inv) :=
        congrArg (fun z => F.map₂ (G.map₂ (η ▷ g)) ≫ z)
          (inversePrelaxMapCompImageIso_hom hF f' g)
      _ = (F.map₂ (G.map₂ (η ▷ g)) ≫
          κf'g.hom ≫ Ωf'g.hom) ≫
          ((κf'.inv ▷ Wg) ≫
            (F.map (G.map f') ◁ κg.inv) ≫ Pf'g.inv) := by
        exact
          (congrArg (fun z => F.map₂ (G.map₂ (η ▷ g)) ≫ z)
            (@Category.assoc targetHom targetCategory _ _ _ _
              κf'g.hom Ωf'g.hom
              ((κf'.inv ▷ Wg) ≫
                (F.map (G.map f') ◁ κg.inv) ≫ Pf'g.inv)).symm).trans
            (@Category.assoc targetHom targetCategory _ _ _ _
              (F.map₂ (G.map₂ (η ▷ g))) (κf'g.hom ≫ Ωf'g.hom)
              ((κf'.inv ▷ Wg) ≫
                (F.map (G.map f') ◁ κg.inv) ≫ Pf'g.inv)).symm
      _ = (κfg.hom ≫ Ωfg.hom ≫ (Wη ▷ Wg)) ≫
          ((κf'.inv ▷ Wg) ≫
            (F.map (G.map f') ◁ κg.inv) ≫ Pf'g.inv) :=
        congrArg
          (fun z => z ≫
            ((κf'.inv ▷ Wg) ≫
              (F.map (G.map f') ◁ κg.inv) ≫ Pf'g.inv))
          hPrefix
      _ = _ := by
        exact
          (@Category.assoc targetHom targetCategory _ _ _ _
            κfg.hom (Ωfg.hom ≫ (Wη ▷ Wg))
            ((κf'.inv ▷ Wg) ≫
              (F.map (G.map f') ◁ κg.inv) ≫ Pf'g.inv)).trans
            (congrArg (fun z => κfg.hom ≫ z)
              (@Category.assoc targetHom targetCategory _ _ _ _
                Ωfg.hom (Wη ▷ Wg)
                ((κf'.inv ▷ Wg) ≫
                  (F.map (G.map f') ◁ κg.inv) ≫ Pf'g.inv)))
  -- Paste the three validated tail squares with fixed prefix and suffix contexts.
  have hTail :
      (κf.inv ▷ Wg) ≫
          (F.map (G.map f) ◁ κg.inv) ≫
          Pfg.inv ≫ F.map₂ (G.map₂ η ▷ G.map g) =
        (Wη ▷ Wg) ≫
          (κf'.inv ▷ Wg) ≫
          (F.map (G.map f') ◁ κg.inv) ≫ Pf'g.inv := by
    calc
      _ = (κf.inv ▷ Wg) ≫
          ((F.map (G.map f) ◁ κg.inv) ≫
            ((F.map₂ (G.map₂ η) ▷ F.map (G.map g)) ≫ Pf'g.inv)) :=
        congrArg
          (fun z => (κf.inv ▷ Wg) ≫
            ((F.map (G.map f) ◁ κg.inv) ≫ z))
          hFη
      _ = (κf.inv ▷ Wg) ≫
          (((F.map (G.map f) ◁ κg.inv) ≫
              (F.map₂ (G.map₂ η) ▷ F.map (G.map g))) ≫ Pf'g.inv) := by
        exact congrArg (fun z => (κf.inv ▷ Wg) ≫ z)
          (@Category.assoc targetHom targetCategory _ _ _ _
            (F.map (G.map f) ◁ κg.inv)
            (F.map₂ (G.map₂ η) ▷ F.map (G.map g)) Pf'g.inv).symm
      _ = (κf.inv ▷ Wg) ≫
          (((F.map₂ (G.map₂ η) ▷ Wg) ≫
              (F.map (G.map f') ◁ κg.inv)) ≫ Pf'g.inv) :=
        congrArg
          (fun z => (κf.inv ▷ Wg) ≫ (z ≫ Pf'g.inv))
          hExchange
      _ = ((κf.inv ▷ Wg) ≫
          (F.map₂ (G.map₂ η) ▷ Wg)) ≫
          ((F.map (G.map f') ◁ κg.inv) ≫ Pf'g.inv) := by
        exact
          (congrArg (fun z => (κf.inv ▷ Wg) ≫ z)
            (@Category.assoc targetHom targetCategory _ _ _ _
              (F.map₂ (G.map₂ η) ▷ Wg)
              (F.map (G.map f') ◁ κg.inv) Pf'g.inv)).trans
            (@Category.assoc targetHom targetCategory _ _ _ _
              (κf.inv ▷ Wg) (F.map₂ (G.map₂ η) ▷ Wg)
              ((F.map (G.map f') ◁ κg.inv) ≫ Pf'g.inv)).symm
      _ = ((Wη ▷ Wg) ≫ (κf'.inv ▷ Wg)) ≫
          ((F.map (G.map f') ◁ κg.inv) ≫ Pf'g.inv) :=
        congrArg
          (fun z => z ≫
            ((F.map (G.map f') ◁ κg.inv) ≫ Pf'g.inv))
          hκWhisker
      _ = _ :=
        @Category.assoc targetHom targetCategory _ _ _ _
          (Wη ▷ Wg) (κf'.inv ▷ Wg)
          ((F.map (G.map f') ◁ κg.inv) ≫ Pf'g.inv)
  have hRight :
      Mfg.hom ≫ F.map₂ (G.map₂ η ▷ G.map g) =
        κfg.hom ≫ Ωfg.hom ≫ (Wη ▷ Wg) ≫
          (κf'.inv ▷ Wg) ≫ (F.map (G.map f') ◁ κg.inv) ≫ Pf'g.inv := by
    have hGrouped :
      Mfg.hom ≫ F.map₂ (G.map₂ η ▷ G.map g) =
        (κfg.hom ≫ Ωfg.hom) ≫
          ((Wη ▷ Wg) ≫ (κf'.inv ▷ Wg) ≫
            (F.map (G.map f') ◁ κg.inv) ≫ Pf'g.inv) := by
      calc
        _ = (κfg.hom ≫ Ωfg.hom ≫
            (κf.inv ▷ Wg) ≫
            (F.map (G.map f) ◁ κg.inv) ≫ Pfg.inv) ≫
            F.map₂ (G.map₂ η ▷ G.map g) :=
          congrArg
            (fun z => z ≫ F.map₂ (G.map₂ η ▷ G.map g))
            (inversePrelaxMapCompImageIso_hom hF f g)
        _ = (κfg.hom ≫ Ωfg.hom) ≫
            ((κf.inv ▷ Wg) ≫
              (F.map (G.map f) ◁ κg.inv) ≫
              Pfg.inv ≫ F.map₂ (G.map₂ η ▷ G.map g)) := by
          exact
            (congrArg (fun z => z ≫ F.map₂ (G.map₂ η ▷ G.map g))
              (@Category.assoc targetHom targetCategory _ _ _ _
                κfg.hom Ωfg.hom
                ((κf.inv ▷ Wg) ≫
                  (F.map (G.map f) ◁ κg.inv) ≫ Pfg.inv)).symm).trans
              ((@Category.assoc targetHom targetCategory _ _ _ _
                (κfg.hom ≫ Ωfg.hom)
                ((κf.inv ▷ Wg) ≫ (F.map (G.map f) ◁ κg.inv) ≫ Pfg.inv)
                (F.map₂ (G.map₂ η ▷ G.map g))).trans
                (congrArg (fun z => (κfg.hom ≫ Ωfg.hom) ≫ z)
                  ((@Category.assoc targetHom targetCategory _ _ _ _
                    (κf.inv ▷ Wg)
                    ((F.map (G.map f) ◁ κg.inv) ≫ Pfg.inv)
                    (F.map₂ (G.map₂ η ▷ G.map g))).trans
                    (congrArg (fun z => (κf.inv ▷ Wg) ≫ z)
                      (@Category.assoc targetHom targetCategory _ _ _ _
                        (F.map (G.map f) ◁ κg.inv) Pfg.inv
                        (F.map₂ (G.map₂ η ▷ G.map g)))))))
        _ = (κfg.hom ≫ Ωfg.hom) ≫
            ((Wη ▷ Wg) ≫
              (κf'.inv ▷ Wg) ≫
              (F.map (G.map f') ◁ κg.inv) ≫ Pf'g.inv) :=
          congrArg (fun z => (κfg.hom ≫ Ωfg.hom) ≫ z) hTail
    have hFinal :
        (κfg.hom ≫ Ωfg.hom) ≫
            ((Wη ▷ Wg) ≫ (κf'.inv ▷ Wg) ≫
              (F.map (G.map f') ◁ κg.inv) ≫ Pf'g.inv) =
          κfg.hom ≫ Ωfg.hom ≫ (Wη ▷ Wg) ≫
            (κf'.inv ▷ Wg) ≫ (F.map (G.map f') ◁ κg.inv) ≫ Pf'g.inv :=
      @Category.assoc targetHom targetCategory _ _ _ _
        κfg.hom Ωfg.hom
        ((Wη ▷ Wg) ≫ (κf'.inv ▷ Wg) ≫
          (F.map (G.map f') ◁ κg.inv) ≫ Pf'g.inv)
    exact hGrouped.trans hFinal
  apply (localMapFullyFaithful hF c k).map_injective
  let σc := objPreimage hF c
  let σk := objPreimage hF k
  let leftFirst : σc ⟶ σk := G.map (f ≫ g)
  let leftMid : σc ⟶ σk := G.map (f' ≫ g)
  let leftLast : σc ⟶ σk := G.map f' ≫ G.map g
  let l0 : leftFirst ⟶ leftMid := G.map₂ (η ▷ g)
  let l1 : leftMid ⟶ leftLast :=
    (inversePrelaxMapCompIso hF f' g).hom
  let rightMid : σc ⟶ σk := G.map f ≫ G.map g
  let r0 : leftFirst ⟶ rightMid :=
    (inversePrelaxMapCompIso hF f g).hom
  let r1 : rightMid ⟶ leftLast :=
    G.map₂ η ▷ G.map g
  change F.map₂ (l0 ≫ l1) = F.map₂ (r0 ≫ r1)
  have hMapLeft :
      F.map₂ (l0 ≫ l1) = F.map₂ l0 ≫ F.map₂ l1 :=
    F.toPrelaxFunctor.map₂_comp l0 l1
  have hMapRight :
      F.map₂ (r0 ≫ r1) = F.map₂ r0 ≫ F.map₂ r1 :=
    F.toPrelaxFunctor.map₂_comp r0 r1
  have hMapLf := inversePrelaxMapCompIso_hom_map hF f' g
  change F.map₂ l1 = Mf'g.hom at hMapLf
  have hMapRf := inversePrelaxMapCompIso_hom_map hF f g
  change F.map₂ r0 = Mfg.hom at hMapRf
  have eLeft :
      F.map₂ (l0 ≫ l1) = F.map₂ l0 ≫ Mf'g.hom :=
    hMapLeft.trans
      (congrArg (fun z => F.map₂ l0 ≫ z) hMapLf)
  have eRight :
      F.map₂ (r0 ≫ r1) = Mfg.hom ≫ F.map₂ r1 :=
    hMapRight.trans
      (congrArg (fun z => z ≫ F.map₂ r1) hMapRf)
  exact eLeft.trans ((hLeft.trans hRight.symm).trans eRight.symm)

/-- The prospective inverse compositor satisfies its right naturality law.
This is one oplax obligation proved before packaging any oplax functor. -/
theorem inversePrelaxMapCompIso_naturality_right (hF : F.IsBiequivalence)
    {c d k : C} (f : c ⟶ d) {g h : d ⟶ k} (η : g ⟶ h) :
    (inversePrelax hF).map₂ (f ◁ η) ≫
        (inversePrelaxMapCompIso hF f h).hom =
      (inversePrelaxMapCompIso hF f g).hom ≫
        (inversePrelax hF).map f ◁ (inversePrelax hF).map₂ η := by
  let G := inversePrelax hF
  -- Use the actual target hom-category; no category of pseudofunctors is needed.
  let targetHom : Type v₂ := F.obj (objPreimage hF c) ⟶ F.obj (objPreimage hF k)
  let targetCategory : Category.{w₂} targetHom := inferInstance
  let Wf := (homTransport hF c d).obj f
  let Wg := (homTransport hF d k).obj g
  let Wh := (homTransport hF d k).obj h
  let Wη := (homTransport hF d k).map η
  let κf := inversePrelaxMapIso hF f
  let κg := inversePrelaxMapIso hF g
  let κh := inversePrelaxMapIso hF h
  let κfg := inversePrelaxMapIso hF (f ≫ g)
  let κfh := inversePrelaxMapIso hF (f ≫ h)
  let Ωfg := homTransportMapCompIso hF f g
  let Ωfh := homTransportMapCompIso hF f h
  let Mfg := inversePrelaxMapCompImageIso hF f g
  let Mfh := inversePrelaxMapCompImageIso hF f h
  let Pfg := F.mapComp (G.map f) (G.map g)
  let Pfh := F.mapComp (G.map f) (G.map h)
  -- Rearranged local-counit naturality at eta.
  have hκη : κg.inv ≫ F.map₂ (G.map₂ η) = Wη ≫ κh.inv := by
    have hNat := inversePrelaxMapIso_naturality hF η
    change F.map₂ (G.map₂ η) ≫ κh.hom = κg.hom ≫ Wη at hNat
    have hEq : F.map₂ (G.map₂ η) = (κg.hom ≫ Wη) ≫ κh.inv :=
      (Iso.eq_comp_inv κh).2 hNat
    exact (Iso.inv_comp_eq κg).2
      (hEq.trans (Category.assoc κg.hom Wη κh.inv))
  -- Original F compositor naturality, conjugated by the two compositor isos.
  have hFη :
      Pfg.inv ≫ F.map₂ (G.map f ◁ G.map₂ η) =
        (F.map (G.map f) ◁ F.map₂ (G.map₂ η)) ≫ Pfh.inv := by
    have hNatF :=
      F.toOplax.mapComp_naturality_right (G.map f) (G.map₂ η)
    change
      F.map₂ (G.map f ◁ G.map₂ η) ≫ Pfh.hom =
        Pfg.hom ≫
          (F.map (G.map f) ◁ F.map₂ (G.map₂ η)) at hNatF
    have hEq :
        F.map₂ (G.map f ◁ G.map₂ η) =
          (Pfg.hom ≫
              (F.map (G.map f) ◁ F.map₂ (G.map₂ η))) ≫ Pfh.inv :=
      (Iso.eq_comp_inv Pfh).2 hNatF
    exact (Iso.inv_comp_eq Pfg).2
      (hEq.trans
        (Category.assoc Pfg.hom
          (F.map (G.map f) ◁ F.map₂ (G.map₂ η)) Pfh.inv))
  have hκWhisker :
      (F.map (G.map f) ◁ κg.inv) ≫
          (F.map (G.map f) ◁ F.map₂ (G.map₂ η)) =
        (F.map (G.map f) ◁ Wη) ≫
          (F.map (G.map f) ◁ κh.inv) := by
    exact
      (Bicategory.whiskerLeft_comp (F.map (G.map f)) κg.inv
          (F.map₂ (G.map₂ η))).symm.trans
        ((congrArg (fun Γ => F.map (G.map f) ◁ Γ) hκη).trans
          (Bicategory.whiskerLeft_comp (F.map (G.map f)) Wη κh.inv))
  have hExchange :
      (κf.inv ▷ Wg) ≫ (F.map (G.map f) ◁ Wη) =
        (Wf ◁ Wη) ≫ (κf.inv ▷ Wh) :=
    (Bicategory.whisker_exchange κf.inv Wη).symm
  -- Pin the two checked prefix squares in the original hom-category of C.
  have hκComp :
      F.map₂ ((inversePrelax hF).map₂ (f ◁ η)) ≫
          (inversePrelaxMapIso hF (f ≫ h)).hom =
        (inversePrelaxMapIso hF (f ≫ g)).hom ≫
          (homTransport hF c k).map (f ◁ η) :=
    inversePrelaxMapIso_naturality hF (f ◁ η)
  have hWComp :
      (homTransport hF c k).map (f ◁ η) ≫ Ωfh.hom =
        Ωfg.hom ≫ (Wf ◁ Wη) :=
    homTransportMapCompIso_naturality_right hF f η
  have hPrefix :
      F.map₂ ((inversePrelax hF).map₂ (f ◁ η)) ≫
          κfh.hom ≫ Ωfh.hom =
        κfg.hom ≫ Ωfg.hom ≫ (Wf ◁ Wη) := by
    calc
      _ = (F.map₂ ((inversePrelax hF).map₂ (f ◁ η)) ≫
          κfh.hom) ≫ Ωfh.hom :=
        (Category.assoc
          (F.map₂ ((inversePrelax hF).map₂ (f ◁ η)))
          κfh.hom Ωfh.hom).symm
      _ = (κfg.hom ≫ (homTransport hF c k).map (f ◁ η)) ≫
          Ωfh.hom :=
        congrArg (fun z => z ≫ Ωfh.hom) hκComp
      _ = κfg.hom ≫
          ((homTransport hF c k).map (f ◁ η) ≫ Ωfh.hom) :=
        Category.assoc _ _ _
      _ = κfg.hom ≫ (Ωfg.hom ≫ (Wf ◁ Wη)) :=
        congrArg (fun z => κfg.hom ≫ z) hWComp
      _ = _ := rfl
  -- Append the fixed suffix explicitly instead of dependent reassociation rewrites.
  have hLeft :
      F.map₂ (G.map₂ (f ◁ η)) ≫ Mfh.hom =
        κfg.hom ≫ Ωfg.hom ≫ (Wf ◁ Wη) ≫
          (κf.inv ▷ Wh) ≫ (F.map (G.map f) ◁ κh.inv) ≫ Pfh.inv := by
    calc
      _ = F.map₂ (G.map₂ (f ◁ η)) ≫
          (κfh.hom ≫ Ωfh.hom ≫
            (κf.inv ▷ Wh) ≫
            (F.map (G.map f) ◁ κh.inv) ≫ Pfh.inv) :=
        congrArg (fun z => F.map₂ (G.map₂ (f ◁ η)) ≫ z)
          (inversePrelaxMapCompImageIso_hom hF f h)
      _ = (F.map₂ (G.map₂ (f ◁ η)) ≫ κfh.hom ≫ Ωfh.hom) ≫
          ((κf.inv ▷ Wh) ≫
            (F.map (G.map f) ◁ κh.inv) ≫ Pfh.inv) := by
        exact
          (congrArg (fun z => F.map₂ (G.map₂ (f ◁ η)) ≫ z)
            (@Category.assoc targetHom targetCategory _ _ _ _
              κfh.hom Ωfh.hom
              ((κf.inv ▷ Wh) ≫
                (F.map (G.map f) ◁ κh.inv) ≫ Pfh.inv)).symm).trans
            (@Category.assoc targetHom targetCategory _ _ _ _
              (F.map₂ (G.map₂ (f ◁ η))) (κfh.hom ≫ Ωfh.hom)
              ((κf.inv ▷ Wh) ≫
                (F.map (G.map f) ◁ κh.inv) ≫ Pfh.inv)).symm
      _ = (κfg.hom ≫ Ωfg.hom ≫ (Wf ◁ Wη)) ≫
          ((κf.inv ▷ Wh) ≫
            (F.map (G.map f) ◁ κh.inv) ≫ Pfh.inv) :=
        congrArg
          (fun z => z ≫
            ((κf.inv ▷ Wh) ≫
              (F.map (G.map f) ◁ κh.inv) ≫ Pfh.inv))
          hPrefix
      _ = _ := by
        exact
          (@Category.assoc targetHom targetCategory _ _ _ _
            κfg.hom (Ωfg.hom ≫ (Wf ◁ Wη))
            ((κf.inv ▷ Wh) ≫
              (F.map (G.map f) ◁ κh.inv) ≫ Pfh.inv)).trans
            (congrArg (fun z => κfg.hom ≫ z)
              (@Category.assoc targetHom targetCategory _ _ _ _
                Ωfg.hom (Wf ◁ Wη)
                ((κf.inv ▷ Wh) ≫
                  (F.map (G.map f) ◁ κh.inv) ≫ Pfh.inv)))
  -- Paste the three validated tail squares with fixed prefix and suffix contexts.
  have hTail :
      (κf.inv ▷ Wg) ≫
          (F.map (G.map f) ◁ κg.inv) ≫
          Pfg.inv ≫ F.map₂ (G.map f ◁ G.map₂ η) =
        (Wf ◁ Wη) ≫
          (κf.inv ▷ Wh) ≫
          (F.map (G.map f) ◁ κh.inv) ≫ Pfh.inv := by
    calc
      _ = (κf.inv ▷ Wg) ≫
          ((F.map (G.map f) ◁ κg.inv) ≫
            ((F.map (G.map f) ◁ F.map₂ (G.map₂ η)) ≫ Pfh.inv)) :=
        congrArg
          (fun z => (κf.inv ▷ Wg) ≫
            ((F.map (G.map f) ◁ κg.inv) ≫ z))
          hFη
      _ = (κf.inv ▷ Wg) ≫
          (((F.map (G.map f) ◁ κg.inv) ≫
              (F.map (G.map f) ◁ F.map₂ (G.map₂ η))) ≫ Pfh.inv) := by
        exact congrArg (fun z => (κf.inv ▷ Wg) ≫ z)
          (@Category.assoc targetHom targetCategory _ _ _ _
            (F.map (G.map f) ◁ κg.inv)
            (F.map (G.map f) ◁ F.map₂ (G.map₂ η)) Pfh.inv).symm
      _ = (κf.inv ▷ Wg) ≫
          (((F.map (G.map f) ◁ Wη) ≫
              (F.map (G.map f) ◁ κh.inv)) ≫ Pfh.inv) :=
        congrArg
          (fun z => (κf.inv ▷ Wg) ≫ (z ≫ Pfh.inv))
          hκWhisker
      _ = ((κf.inv ▷ Wg) ≫
          (F.map (G.map f) ◁ Wη)) ≫
          ((F.map (G.map f) ◁ κh.inv) ≫ Pfh.inv) := by
        exact
          (congrArg (fun z => (κf.inv ▷ Wg) ≫ z)
            (@Category.assoc targetHom targetCategory _ _ _ _
              (F.map (G.map f) ◁ Wη)
              (F.map (G.map f) ◁ κh.inv) Pfh.inv)).trans
            (@Category.assoc targetHom targetCategory _ _ _ _
              (κf.inv ▷ Wg) (F.map (G.map f) ◁ Wη)
              ((F.map (G.map f) ◁ κh.inv) ≫ Pfh.inv)).symm
      _ = ((Wf ◁ Wη) ≫ (κf.inv ▷ Wh)) ≫
          ((F.map (G.map f) ◁ κh.inv) ≫ Pfh.inv) :=
        congrArg
          (fun z => z ≫
            ((F.map (G.map f) ◁ κh.inv) ≫ Pfh.inv))
          hExchange
      _ = _ :=
        @Category.assoc targetHom targetCategory _ _ _ _
          (Wf ◁ Wη) (κf.inv ▷ Wh)
          ((F.map (G.map f) ◁ κh.inv) ≫ Pfh.inv)
  have hRight :
      Mfg.hom ≫ F.map₂ (G.map f ◁ G.map₂ η) =
        κfg.hom ≫ Ωfg.hom ≫ (Wf ◁ Wη) ≫
          (κf.inv ▷ Wh) ≫ (F.map (G.map f) ◁ κh.inv) ≫ Pfh.inv := by
    have hGrouped :
      Mfg.hom ≫ F.map₂ (G.map f ◁ G.map₂ η) =
        (κfg.hom ≫ Ωfg.hom) ≫
          ((Wf ◁ Wη) ≫ (κf.inv ▷ Wh) ≫
            (F.map (G.map f) ◁ κh.inv) ≫ Pfh.inv) := by
      calc
        _ = (κfg.hom ≫ Ωfg.hom ≫
            (κf.inv ▷ Wg) ≫
            (F.map (G.map f) ◁ κg.inv) ≫ Pfg.inv) ≫
            F.map₂ (G.map f ◁ G.map₂ η) :=
          congrArg
            (fun z => z ≫ F.map₂ (G.map f ◁ G.map₂ η))
            (inversePrelaxMapCompImageIso_hom hF f g)
        _ = (κfg.hom ≫ Ωfg.hom) ≫
            ((κf.inv ▷ Wg) ≫
              (F.map (G.map f) ◁ κg.inv) ≫
              Pfg.inv ≫ F.map₂ (G.map f ◁ G.map₂ η)) := by
          exact
            (congrArg (fun z => z ≫ F.map₂ (G.map f ◁ G.map₂ η))
              (@Category.assoc targetHom targetCategory _ _ _ _
                κfg.hom Ωfg.hom
                ((κf.inv ▷ Wg) ≫
                  (F.map (G.map f) ◁ κg.inv) ≫ Pfg.inv)).symm).trans
              ((@Category.assoc targetHom targetCategory _ _ _ _
                (κfg.hom ≫ Ωfg.hom)
                ((κf.inv ▷ Wg) ≫ (F.map (G.map f) ◁ κg.inv) ≫ Pfg.inv)
                (F.map₂ (G.map f ◁ G.map₂ η))).trans
                (congrArg (fun z => (κfg.hom ≫ Ωfg.hom) ≫ z)
                  ((@Category.assoc targetHom targetCategory _ _ _ _
                    (κf.inv ▷ Wg)
                    ((F.map (G.map f) ◁ κg.inv) ≫ Pfg.inv)
                    (F.map₂ (G.map f ◁ G.map₂ η))).trans
                    (congrArg (fun z => (κf.inv ▷ Wg) ≫ z)
                      (@Category.assoc targetHom targetCategory _ _ _ _
                        (F.map (G.map f) ◁ κg.inv) Pfg.inv
                        (F.map₂ (G.map f ◁ G.map₂ η)))))))
        _ = (κfg.hom ≫ Ωfg.hom) ≫
            ((Wf ◁ Wη) ≫
              (κf.inv ▷ Wh) ≫
              (F.map (G.map f) ◁ κh.inv) ≫ Pfh.inv) :=
          congrArg (fun z => (κfg.hom ≫ Ωfg.hom) ≫ z) hTail
    have hFinal :
        (κfg.hom ≫ Ωfg.hom) ≫
            ((Wf ◁ Wη) ≫ (κf.inv ▷ Wh) ≫
              (F.map (G.map f) ◁ κh.inv) ≫ Pfh.inv) =
          κfg.hom ≫ Ωfg.hom ≫ (Wf ◁ Wη) ≫
            (κf.inv ▷ Wh) ≫ (F.map (G.map f) ◁ κh.inv) ≫ Pfh.inv :=
      @Category.assoc targetHom targetCategory _ _ _ _
        κfg.hom Ωfg.hom
        ((Wf ◁ Wη) ≫ (κf.inv ▷ Wh) ≫
          (F.map (G.map f) ◁ κh.inv) ≫ Pfh.inv)
    exact hGrouped.trans hFinal
  apply (localMapFullyFaithful hF c k).map_injective
  let σc := objPreimage hF c
  let σk := objPreimage hF k
  let leftFirst : σc ⟶ σk := G.map (f ≫ g)
  let leftMid : σc ⟶ σk := G.map (f ≫ h)
  let leftLast : σc ⟶ σk := G.map f ≫ G.map h
  let l0 : leftFirst ⟶ leftMid := G.map₂ (f ◁ η)
  let l1 : leftMid ⟶ leftLast :=
    (inversePrelaxMapCompIso hF f h).hom
  let rightMid : σc ⟶ σk := G.map f ≫ G.map g
  let r0 : leftFirst ⟶ rightMid :=
    (inversePrelaxMapCompIso hF f g).hom
  let r1 : rightMid ⟶ leftLast :=
    G.map f ◁ G.map₂ η
  change F.map₂ (l0 ≫ l1) = F.map₂ (r0 ≫ r1)
  have hMapLeft :
      F.map₂ (l0 ≫ l1) = F.map₂ l0 ≫ F.map₂ l1 :=
    F.toPrelaxFunctor.map₂_comp l0 l1
  have hMapRight :
      F.map₂ (r0 ≫ r1) = F.map₂ r0 ≫ F.map₂ r1 :=
    F.toPrelaxFunctor.map₂_comp r0 r1
  have hMapLf := inversePrelaxMapCompIso_hom_map hF f h
  change F.map₂ l1 = Mfh.hom at hMapLf
  have hMapRf := inversePrelaxMapCompIso_hom_map hF f g
  change F.map₂ r0 = Mfg.hom at hMapRf
  have eLeft :
      F.map₂ (l0 ≫ l1) = F.map₂ l0 ≫ Mfh.hom :=
    hMapLeft.trans
      (congrArg (fun z => F.map₂ l0 ≫ z) hMapLf)
  have eRight :
      F.map₂ (r0 ≫ r1) = Mfg.hom ≫ F.map₂ r1 :=
    hMapRight.trans
      (congrArg (fun z => z ≫ F.map₂ r1) hMapRf)
  exact eLeft.trans ((hLeft.trans hRight.symm).trans eRight.symm)

end CategoryTheory.Pseudofunctor.IsBiequivalence
