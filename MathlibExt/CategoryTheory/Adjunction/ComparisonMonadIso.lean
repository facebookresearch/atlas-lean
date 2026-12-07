/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Comparing monads induced by adjunctions

Let C,D be arbitrary categories with independent object and morphism universes. Natural
isomorphisms e:L≅L' and s:R≅R' compare the endofunctors RL and R'L' by i_X=R(e_X)≫s_{L'X}. For
adjunctions L⊣R and L'⊣R', compatibility with their units and counits makes i an isomorphism of
the induced monads.

The same construction gives the monad isomorphism associated to uniqueness of right adjoints to
a fixed left functor. A monad is also isomorphic to its transport along an isomorphism of the
underlying endofunctor. The component and multiplication formulas retain the order of
composition.

The counit characteristic determines the transpose of a composite through the adjunction.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
universe v₁ u₁ v₂ u₂

open CategoryTheory

namespace CategoryTheory.Adjunction

private theorem comparison_hcomp_hom_app
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {L L' : C ⥤ D} {R R' : D ⥤ C} (e : L ≅ L') (s : R ≅ R') (X : C) :
    (NatIso.hcomp e s).hom.app X = R.map (e.hom.app X) ≫ s.hom.app (L'.obj X) := by
  change (e.hom ◫ s.hom).app X = _
  rw [NatTrans.hcomp_app]
  exact (s.hom.naturality (e.hom.app X)).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- Let C,D be categories with independent object and morphism universes (u₁,v₁),(u₂,v₂). Let a:L⊣R
and b:L'⊣R' be adjunctions, with natural isomorphisms e:L≅L' and s:R≅R'. Write T=RL, S=R'L', and
i_X=R(e_X)≫s_{L'X}:TX→SX. Assume L'(s_Y)≫ε^b_Y=e^{-1}_{RY}≫ε^a_Y for every Y∈D. Then
μ^T_X≫i_X=(T(i_X)≫i_{SX})≫μ^S_X for every X∈C. Both composites have source T(TX) and target SX. -/
theorem comparisonEndofunctorIso_mul
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {L L' : C ⥤ D} {R R' : D ⥤ C} (a : L ⊣ R) (b : L' ⊣ R')
    (e : L ≅ L') (s : R ≅ R')
    (hε : ∀ Y : D, L'.map (s.hom.app Y) ≫ b.counit.app Y =
      e.inv.app (R.obj Y) ≫ a.counit.app Y)
    (X : C) :
    a.toMonad.μ.app X ≫ (NatIso.hcomp e s).hom.app X =
      (a.toMonad.map ((NatIso.hcomp e s).hom.app X) ≫
        (NatIso.hcomp e s).hom.app (b.toMonad.obj X)) ≫ b.toMonad.μ.app X := by
  simp only [comparison_hcomp_hom_app]
  let Y := L'.obj X
  let c := R.map (e.hom.app X) ≫ s.hom.app Y
  have hnε : e.hom.app (R.obj Y) ≫ L'.map (s.hom.app Y) ≫ b.counit.app Y =
      a.counit.app Y := by
    rw [hε, Iso.hom_inv_id_app_assoc]
  have hnL := e.hom.naturality c
  have hinside : L.map c ≫ e.hom.app (R'.obj Y) ≫ b.counit.app Y =
      a.counit.app (L.obj X) ≫ e.hom.app X := by
    rw [← Category.assoc, hnL]
    dsimp only [c]
    rw [L'.map_comp]
    have hnE := e.hom.naturality (R.map (e.hom.app X))
    rw [← Category.assoc, ← hnE, Category.assoc, Category.assoc, hnε]
    exact a.counit.naturality (e.hom.app X)
  change R.map (a.counit.app (L.obj X)) ≫
      (R.map (e.hom.app X) ≫ s.hom.app (L'.obj X)) =
    (R.map (L.map (R.map (e.hom.app X) ≫ s.hom.app (L'.obj X))) ≫
      (R.map (e.hom.app (R'.obj (L'.obj X))) ≫ s.hom.app (L'.obj (R'.obj (L'.obj X))))) ≫
      R'.map (b.counit.app (L'.obj X))
  symm
  calc
    _ = R.map (L.map c) ≫ (R.map (e.hom.app (R'.obj Y)) ≫
        (s.hom.app (L'.obj (R'.obj Y)) ≫ R'.map (b.counit.app Y))) := by
      rw [Category.assoc, Category.assoc]
    _ = R.map (L.map c) ≫ (R.map (e.hom.app (R'.obj Y)) ≫
        (R.map (b.counit.app Y) ≫ s.hom.app Y)) := by
      have hn := s.hom.naturality (b.counit.app Y)
      dsimp only [Functor.id_obj, Functor.comp_obj] at hn
      rw [← hn]
    _ = R.map (L.map c ≫ e.hom.app (R'.obj Y) ≫ b.counit.app Y) ≫ s.hom.app Y := by
      rw [R.map_comp, R.map_comp, Category.assoc, Category.assoc]
    _ = R.map (a.counit.app (L.obj X) ≫ e.hom.app X) ≫ s.hom.app Y := by rw [hinside]
    _ = R.map (a.counit.app (L.obj X)) ≫ (R.map (e.hom.app X) ≫ s.hom.app Y) := by
      rw [R.map_comp, Category.assoc]

/-- Let C,D be categories with independent object and morphism universes (u₁,v₁),(u₂,v₂). Let a:L⊣R
and b:L'⊣R' be adjunctions, with natural isomorphisms e:L≅L' and s:R≅R'. Write T=RL, S=R'L', and
i_X=R(e_X)≫s_{L'X}:TX→SX. If η^a_X≫R(e_X)≫s_{L'X}=η^b_X for every X and
L'(s_Y)≫ε^b_Y=e^{-1}_{RY}≫ε^a_Y for every Y, then the induced monads T and S are isomorphic. The
forward component is i_X, and it preserves both unit and multiplication. -/
def comparisonMonadIso
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {L L' : C ⥤ D} {R R' : D ⥤ C} (a : L ⊣ R) (b : L' ⊣ R')
    (e : L ≅ L') (s : R ≅ R')
    (hη : ∀ X : C, a.unit.app X ≫ R.map (e.hom.app X) ≫ s.hom.app (L'.obj X) = b.unit.app X)
    (hε : ∀ Y : D, L'.map (s.hom.app Y) ≫ b.counit.app Y =
      e.inv.app (R.obj Y) ≫ a.counit.app Y) : a.toMonad ≅ b.toMonad :=
  MonadIso.mk (NatIso.hcomp e s)
    (fun X => by
      have hcomp : (NatIso.hcomp e s).hom.app X =
          R.map (e.hom.app X) ≫ s.hom.app (L'.obj X) := by
        change (e.hom ◫ s.hom).app X = _
        rw [NatTrans.hcomp_app]
        exact (s.hom.naturality (e.hom.app X)).symm
      exact (congrArg (fun q => a.unit.app X ≫ q) hcomp).trans (hη X))
    (comparisonEndofunctorIso_mul a b e s hε)

set_option backward.isDefEq.respectTransparency.types false in
/-- Let C,D be categories with independent object and morphism universes (u₁,v₁),(u₂,v₂). Let L⊣R,
X,Y∈C, M,V,W∈D, k:X→RM, f:X→Y, b:Y→RM, m:LX→V, n:LY→W, t:V→W, c:W→M, and d:V→M. If L(k)≫ε_M=m≫d,
L(b)≫ε_M=n≫c, L(f)≫n=m≫t, and t≫c=d, then k=f≫b. The adjunction identifies the two arrows
through their equal counit characteristics. -/
theorem hom_eq_comp_of_counit_square
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)
    {X Y : C} {M V W : D}
    (k : X ⟶ R.obj M) (f : X ⟶ Y) (b : Y ⟶ R.obj M)
    (m : L.obj X ⟶ V) (n : L.obj Y ⟶ W) (t : V ⟶ W) (c : W ⟶ M) (d : V ⟶ M)
    (hk : L.map k ≫ a.counit.app M = m ≫ d)
    (hb : L.map b ≫ a.counit.app M = n ≫ c)
    (hf : L.map f ≫ n = m ≫ t) (ht : t ≫ c = d) : k = f ≫ b := by
  apply (a.homEquiv _ _).symm.injective
  rw [a.homEquiv_counit, a.homEquiv_counit]
  rw [L.map_comp, Category.assoc, hb, ← Category.assoc, hf, Category.assoc, ht, hk]


set_option backward.isDefEq.respectTransparency.types false in
/-- Let C be a category with independent object and morphism universes u₁,v₁. For a monad T on C, an
endofunctor F, and a natural isomorphism i:T≅F of underlying functors, T is isomorphic as a
monad to the transported monad on F. The forward monad morphism has components i_X; the
transported unit is η^T_X≫i_X, and multiplication is transported through the two inverse
comparison factors. -/
def monadTransportIso
    {C : Type u₁} [Category.{v₁} C] (T : Monad C) {F : C ⥤ C}
    (i : T.toFunctor ≅ F) : T ≅ T.transport i :=
  MonadIso.mk i (fun X => by rfl) (fun X => by
    change T.μ.app X ≫ i.hom.app X =
      (T.map (i.hom.app X) ≫ i.hom.app (F.obj X)) ≫
        ((i.inv ◫ i.inv).app X ≫ T.μ.app X ≫ i.hom.app X)
    rw [NatTrans.hcomp_app, Category.assoc, Category.assoc]
    rw [Iso.hom_inv_id_app_assoc, ← T.map_comp_assoc, Iso.hom_inv_id_app,
      T.map_id, Category.id_comp])

set_option backward.isDefEq.respectTransparency.types false in
/-- Let C,D be categories with independent object and morphism universes (u₁,v₁),(u₂,v₂). For
adjunctions a:L⊣R and b:L⊣R' with the same left functor, uniqueness of right adjoints gives
s:R≅R'. The induced monads RL and R'L are canonically isomorphic, with forward component
s_{LX}:R(LX)→R'(LX). The adjunction unit and counit comparison identities supply the monad laws. -/
def rightAdjointMonadIso
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {L : C ⥤ D} {R R' : D ⥤ C} (a : L ⊣ R) (b : L ⊣ R') : a.toMonad ≅ b.toMonad :=
  comparisonMonadIso a b (Iso.refl _) (Adjunction.rightAdjointUniq a b)
    (fun X => by
      change a.unit.app X ≫ R.map (𝟙 (L.obj X)) ≫
        (Adjunction.rightAdjointUniq a b).hom.app (L.obj X) = b.unit.app X
      rw [R.map_id]
      exact (congrArg (fun f => a.unit.app X ≫ f)
        (Category.id_comp ((Adjunction.rightAdjointUniq a b).hom.app (L.obj X)))).trans
          (Adjunction.unit_rightAdjointUniq_hom_app a b X))
    (fun Y => by
      change L.map ((Adjunction.rightAdjointUniq a b).hom.app Y) ≫ b.counit.app Y =
        (𝟙 (L.obj (R.obj Y))) ≫ a.counit.app Y
      rw [Category.id_comp]
      exact Adjunction.rightAdjointUniq_hom_app_counit a b Y)

set_option backward.isDefEq.respectTransparency.types false in
/-- Let C,D be categories with independent object and morphism universes (u₁,v₁),(u₂,v₂). For a:L⊣R
and b:L⊣R', let s:R≅R' be their canonical right-adjoint uniqueness isomorphism. At X∈C, the
forward component of the induced monad isomorphism RL≅R'L equals s_{LX}. Its source and target
are R(LX) and R'(LX). -/
theorem rightAdjointMonadIso_hom_app
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {L : C ⥤ D} {R R' : D ⥤ C} (a : L ⊣ R) (b : L ⊣ R') (X : C) :
    (rightAdjointMonadIso a b).hom.app X =
      (Adjunction.rightAdjointUniq a b).hom.app (L.obj X) := by
  change (NatIso.hcomp (Iso.refl L) (Adjunction.rightAdjointUniq a b)).hom.app X = _
  rw [comparison_hcomp_hom_app, Iso.refl_hom, NatTrans.id_app, R.map_id, Category.id_comp]

/-- Let C be a category with independent object and morphism universes u₁,v₁. For a monad T, an
endofunctor F, and a natural isomorphism i:T≅F of underlying functors, the canonical monad
isomorphism T≅transport_i(T) has forward component i_X:TX→FX at every X∈C. -/
theorem monadTransportIso_hom_app
    {C : Type u₁} [Category.{v₁} C] (T : Monad C) {F : C ⥤ C}
    (i : T.toFunctor ≅ F) (X : C) : (monadTransportIso T i).hom.app X = i.hom.app X := rfl

end CategoryTheory.Adjunction
