/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleUniversalConeModelsConeDesc

/-!
# Maps between DG-module cones

For closed maps `f : M ⟶ N` and `g : M' ⟶ N'` of right DG modules with cone models `Q` and
`Q'`, closed maps `a : M ⟶ M'` and `b : N ⟶ N'`, and a degree `-1` map `h : M ⟶ N'` with
`d h = f ≫ b - a ≫ g`, the map from the cone of `f` to the cone of `g` is the cone descent of
`b ≫ Q'.inclusion` along the homotopy `h ≫ Q'.inclusion + a ≫ ι`, where `ι : M' ⟶ Q'.module`
is the degree `-1` inclusion of the shifted block of the cone of `g`. The inclusion `ι` is
natural because the cone action carries the sign `(-1)^p` on that block.
-/

open CategoryTheory Opposite
open CochainComplex CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGModuleUniversalConeModels
open WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

universe u

variable {k : Type u} [Field k] {C : DGCat k}

section Inl

variable {M N : RightModule k C}

/-- The component at `x` of the degree `-1` inclusion of the shifted block of a cone. -/
private noncomputable def inlComponent {g : M ⟶ N} (S : ModuleConeModel g) (x : Cᵒᵖ) :
    DGHom k (-1) (M.toEnrichedFunctor.obj x) (S.module.toEnrichedFunctor.obj x) :=
  ((mappingCone.inl (moduleComponent g x)).comp (Cochain.ofHom (S.valueIso x).inv)
    (add_zero _) : Cochain _ _ (-1))

private theorem inlComponent_v {g : M ⟶ N} (S : ModuleConeModel g) (x : Cᵒᵖ) (i j : ℤ)
    (hij : i + -1 = j) :
    (inlComponent S x : Cochain _ _ (-1)).v i j hij =
      (mappingCone.inl (moduleComponent g x)).v i j hij ≫ (S.valueIso x).inv.f j := by
  rw [inlComponent, Cochain.comp_v _ _ (add_zero _) i j j hij (add_zero j), Cochain.ofHom_v]

private theorem coneValueIso_inv_action {g : M ⟶ N} (S : ModuleConeModel g)
    (x y : Cᵒᵖ) (p r : ℤ) (a : DGHom k p x y) :
    (S.valueIso x).inv.f r ≫
        (S.module.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r (r + p) rfl =
      coneActionDegree g x y p r a ≫ (S.valueIso y).inv.f (r + p) := by
  rw [← cancel_mono ((S.valueIso y).hom.f (r + p)), Category.assoc, S.action_eq x y p r a,
    Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f,
    Category.comp_id, ← Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
    HomologicalComplex.id_f, Category.id_comp]

/-- On the shifted block, the cone action is `(-1)^p` times the action of `M`. -/
private theorem inl_coneAction {g : M ⟶ N} (x y : Cᵒᵖ) (p r : ℤ) (a : DGHom k p x y) :
    (mappingCone.inl (moduleComponent g x)).v (r + 1) r (by omega) ≫
        coneActionDegree g x y p r a =
      p.negOnePow • ((M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v (r + 1) (r + p + 1)
        (by omega) ≫ (mappingCone.inl (moduleComponent g y)).v (r + p + 1) (r + p) (by omega)) := by
  simp only [coneActionDegree, Preadditive.comp_add, Linear.units_smul_comp,
    Linear.comp_units_smul, ← Category.assoc, mappingCone.inl_v_fst_v, mappingCone.inl_v_snd_v,
    Limits.zero_comp, add_zero, Category.id_comp]

private theorem inlComponent_natural {g : M ⟶ N} (S : ModuleConeModel g) :
    DGFunctor.IsNatural (F := M) (G := S.module) (n := -1) (inlComponent S) := by
  rw [DGFunctor.isNatural_iff]
  intro x y p a
  have ha : (p * -1).negOnePow = p.negOnePow := by
    rw [Int.negOnePow_eq_iff]
    exact ⟨-p, by ring⟩
  have hb : (-1 * p).negOnePow = p.negOnePow := by
    rw [Int.negOnePow_eq_iff]
    exact ⟨-p, by ring⟩
  rw [dgComp_linearHomComplex, dgComp_linearHomComplex, ha, hb, smul_smul, Int.units_mul_self,
    one_smul]
  refine Cochain.ext _ _ (fun i j hij => ?_)
  obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩
  have hj : j = r + p := by omega
  subst hj
  rw [Cochain.units_smul_v, Cochain.comp_v _ _ _ (r + 1) (r + p + 1) (r + p) (by omega) (by omega),
    Cochain.comp_v _ _ _ (r + 1) r (r + p) (by omega) (by omega), inlComponent_v, inlComponent_v,
    Category.assoc, coneValueIso_inv_action, reassoc_of% inl_coneAction,
    Linear.units_smul_comp, Category.assoc]

/-- The degree `-1` inclusion `M ⟶ S.module` of the shifted block of the cone. -/
private noncomputable def coneInl {g : M ⟶ N} (S : ModuleConeModel g) : DGHom k (-1) M S.module :=
  (DGFunctor.dgHomEquiv k M S.module (-1)).symm
    ⟨inlComponent S, DGFunctor.mem_natTransSubmodule.mpr (inlComponent_natural S)⟩

private theorem dgApp_coneInl {g : M ⟶ N} (S : ModuleConeModel g) (x : Cᵒᵖ) :
    DGFunctor.dgApp k (-1) x (coneInl S) = inlComponent S x :=
  DGFunctor.dgApp_dgHomEquiv_symm_apply k _ x

end Inl

private theorem dgApp_moduleCycle {M N : RightModule k C} (a : M ⟶ N) (x : Cᵒᵖ) :
    (DGFunctor.dgApp k 0 x (moduleCycle a) : Cochain _ _ 0) =
      Cochain.ofHom (moduleComponent a x) := by
  refine Cochain.ext _ _ (fun p q hpq => ?_)
  obtain rfl : q = p := by omega
  rw [Cochain.ofHom_v, moduleCycle, DGFunctor.dgApp_homEquivDGCycles_apply]
  simp only [moduleComponent, Cocycle.homOf, Cocycle.mk, DGNatTrans.dgApp_eq_dgClosedHom]

private theorem dgDifferential_moduleCycle {M N : RightModule k C} (a : M ⟶ N) :
    dgDifferential k 0 (moduleCycle a) = 0 :=
  (mem_dgCycles k).mp (DGFunctor.homEquivDGCycles k M N a).property

private theorem moduleCycle_comp {M N P : RightModule k C} (a : M ⟶ N) (b : N ⟶ P) :
    moduleCycle (a ≫ b) = dgComp k (moduleCycle a) (moduleCycle b) (add_zero 0) := by
  rw [moduleCycle, moduleCycle, moduleCycle, DGFunctor.homEquivDGCycles_comp, dgCompZero_def]

/-- The boundary of the inclusion of the shifted block is the inclusion of the base. -/
private theorem dgDifferential_coneInl {M N : RightModule k C} {g : M ⟶ N}
    (S : ModuleConeModel g) :
    dgDifferential k (-1) (coneInl S) = moduleCycle (g ≫ S.inclusion) := by
  refine DGFunctor.dgHom_ext k fun x => ?_
  rw [DGFunctor.dgApp_dgDifferential, dgApp_coneInl, dgDifferential_linearHomComplex]
  change δ (-1) 0 ((mappingCone.inl (moduleComponent g x)).comp
    (Cochain.ofHom (S.valueIso x).inv) (add_zero _)) =
      (DGFunctor.dgApp k 0 x (moduleCycle (g ≫ S.inclusion)) : Cochain _ _ 0)
  rw [dgApp_moduleCycle, moduleComponent_comp, δ_comp_ofHom, mappingCone.δ_inl,
    ← Cochain.ofHom_comp]
  refine congrArg Cochain.ofHom (HomologicalComplex.hom_ext _ _ fun r => ?_)
  have hv : (S.valueIso x).hom.f r ≫ (S.valueIso x).inv.f r = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f]
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    ← S.inclusion_eq x r]
  simp only [Category.assoc, hv, Category.comp_id]

section Map

variable {M N M' N' : RightModule k C} {f : M ⟶ N} {g : M' ⟶ N'}

/-- The homotopy `h ≫ Q'.inclusion + a ≫ ι` along which the cone map descends. -/
private noncomputable def mapHomotopy (Q' : ModuleConeModel g) (a : M ⟶ M')
    (h : DGHom k (-1) M N') : DGHom k (-1) M Q'.module :=
  dgComp k h (moduleCycle Q'.inclusion) (add_zero (-1)) +
    dgComp k (moduleCycle a) (coneInl Q') (zero_add (-1))

private theorem mapHomotopy_boundary (Q' : ModuleConeModel g) (a : M ⟶ M') (b : N ⟶ N')
    (h : DGHom k (-1) M N')
    (boundary : dgDifferential k (-1) h = moduleCycle (f ≫ b) - moduleCycle (a ≫ g)) :
    dgDifferential k (-1) (mapHomotopy Q' a h) = moduleCycle (f ≫ b ≫ Q'.inclusion) := by
  rw [mapHomotopy, map_add, dgDifferential_dgComp, dgDifferential_dgComp, boundary,
    dgDifferential_moduleCycle, dgDifferential_moduleCycle, dgDifferential_coneInl, dgComp_zero,
    smul_zero, add_zero, zero_dgComp, zero_add, sub_eq_add_neg, add_dgComp, neg_dgComp,
    Int.negOnePow_zero, one_smul, ← moduleCycle_comp, ← moduleCycle_comp, ← moduleCycle_comp,
    Category.assoc, Category.assoc, neg_add_cancel_right]

private theorem coneMap_block (Q' : ModuleConeModel g) (a : M ⟶ M') (h : DGHom k (-1) M N')
    (x : Cᵒᵖ) (r : ℤ) :
    (DGFunctor.dgApp k (-1) x (mapHomotopy Q' a h) : Cochain _ _ (-1)).v (r + 1) r (by omega) ≫
        (Q'.valueIso x).hom.f r =
      (moduleComponent a x).f (r + 1) ≫
          (mappingCone.inl (moduleComponent g x)).v (r + 1) r (by omega) +
        (DGFunctor.dgApp k (-1) x h : Cochain _ _ (-1)).v (r + 1) r (by omega) ≫
          (mappingCone.inr (moduleComponent g x)).f r := by
  have hv : (Q'.valueIso x).inv.f r ≫ (Q'.valueIso x).hom.f r = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]
  rw [mapHomotopy, map_add, DGFunctor.dgApp_dgComp, DGFunctor.dgApp_dgComp,
    dgComp_linearHomComplex, dgComp_linearHomComplex, dgApp_coneInl]
  simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul]
  rw [dgApp_moduleCycle, dgApp_moduleCycle, Cochain.add_v,
    Cochain.comp_v _ _ _ (r + 1) r r (by omega) (add_zero r),
    Cochain.comp_v _ _ _ (r + 1) (r + 1) r (add_zero _) (by omega), Cochain.ofHom_v,
    Cochain.ofHom_v, inlComponent_v, Preadditive.add_comp]
  simp only [Category.assoc, Q'.inclusion_eq x r, hv, Category.comp_id]
  exact add_comm _ _

private theorem coneMap_desc_block (Q' : ModuleConeModel g) (a : M ⟶ M') (b : N ⟶ N')
    (h : DGHom k (-1) M N') (x : Cᵒᵖ) (r : ℤ) :
    (mappingCone.descCochain (moduleComponent f x)
        (DGFunctor.dgApp k (-1) x (mapHomotopy Q' a h) : Cochain _ _ (-1))
        (Cochain.ofHom (moduleComponent (b ≫ Q'.inclusion) x)) (by omega)).v r r (by omega) ≫
        (Q'.valueIso x).hom.f r =
      (CochainComplex.mappingCone.fst (moduleComponent f x)).val.v r (r + 1) rfl ≫
          ((moduleComponent a x).f (r + 1) ≫
            (CochainComplex.mappingCone.inl (moduleComponent g x)).v (r + 1) r (by omega) +
            (DGFunctor.dgApp k (-1) x h : Cochain _ _ (-1)).v (r + 1) r (by omega) ≫
              (CochainComplex.mappingCone.inr (moduleComponent g x)).f r) +
        (CochainComplex.mappingCone.snd (moduleComponent f x)).v r r (by omega) ≫
          (moduleComponent b x).f r ≫
            (CochainComplex.mappingCone.inr (moduleComponent g x)).f r := by
  rw [mappingCone.descCochain, Cochain.add_v,
    Cochain.comp_v _ _ _ r (r + 1) r rfl (by omega),
    Cochain.comp_v _ _ _ r r r (add_zero r) (add_zero r), Cochain.ofHom_v,
    Preadditive.add_comp, Category.assoc, Category.assoc, coneMap_block, moduleComponent_comp,
    HomologicalComplex.comp_f (moduleComponent b x) (moduleComponent Q'.inclusion x) r]
  simp only [Category.assoc, Q'.inclusion_eq x r]

end Map

namespace WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

/-- For closed maps $f : M \to N$ and $g : M' \to N'$ of right DG modules over a DG category $C$
over a field $k$, with cone models $Q$ of $f$ and $Q'$ of $g$, closed maps $a : M \to M'$ and
$b : N \to N'$, and a degree $-1$ map $h : M \to N'$ with $dh = b \circ f - g \circ a$: a map from
the cone of $f$ to the cone of $g$ which, at every object of $C$ and under the identifications of
$Q$ and $Q'$ with the mapping cones of the components of $f$ and $g$ (in degree $r$, the terms
$M^{r+1} \oplus N^r$ and $(M')^{r+1} \oplus (N')^r$, with the conventions of
`CochainComplex.mappingCone`), has the blocks $a : M^{r+1} \to (M')^{r+1}$,
$h : M^{r+1} \to (N')^r$ and $b : N^r \to (N')^r$. -/
@[nolint defsWithUnderscore]
public noncomputable def dg_diagram_cone_map (k : Type u) [Field k] (C : DGCat k)
    (M N M' N' : RightModule k C) (f : M ⟶ N) (g : M' ⟶ N')
    (Q : ModuleConeModel f) (Q' : ModuleConeModel g) (a : M ⟶ M') (b : N ⟶ N')
    (h : DGHom k (-1) M N')
    (boundary : dgDifferential k (-1) h = moduleCycle (f ≫ b) - moduleCycle (a ≫ g)) :
  ModuleConeMapModel f g Q Q' a b h boundary where
  map := (dg_diagram_cone_desc k C M N Q'.module f Q (b ≫ Q'.inclusion) (mapHomotopy Q' a h)
    (mapHomotopy_boundary Q' a b h boundary)).map
  normalized x r := by
    rw [(dg_diagram_cone_desc k C M N Q'.module f Q (b ≫ Q'.inclusion) (mapHomotopy Q' a h)
      (mapHomotopy_boundary Q' a b h boundary)).normalized x r, Category.assoc,
      coneMap_desc_block]

end WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted
