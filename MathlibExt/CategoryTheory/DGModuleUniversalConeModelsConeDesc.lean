/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleUniversalConeModels

/-!
# Descent from a DG-module cone

For a closed map `f : M ⟶ N` of right DG modules with a cone model `Q`, a closed map
`b : N ⟶ V` and a degree `-1` map `h : M ⟶ V` with `d h = f ≫ b`, the descent map from the
cone is, at every object, the mapping-cone descent of the components of `h` and `b`, transported
along the value isomorphism of `Q`. On the shifted block the cone action carries the sign
`(-1)^p`, which the degree `-1` naturality of `h` produces as well, so these components are
natural.
-/

open CategoryTheory Opposite
open CochainComplex CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGModuleUniversalConeModels

universe u

variable {k : Type u} [Field k] {C : DGCat k} {M N V : RightModule k C}

private theorem moduleComponent_f (f : M ⟶ N) (x : Cᵒᵖ) (i : ℤ) :
    (moduleComponent f x).f i = (f.dgApp x : Cochain _ _ 0).v i i (add_zero i) := rfl

private theorem dgApp_moduleCycle (a : M ⟶ N) (x : Cᵒᵖ) :
    (DGFunctor.dgApp k 0 x (moduleCycle a) : Cochain _ _ 0) =
      Cochain.ofHom (moduleComponent a x) := by
  refine Cochain.ext _ _ (fun p q hpq => ?_)
  obtain rfl : q = p := by omega
  rw [Cochain.ofHom_v, moduleCycle, DGFunctor.dgApp_homEquivDGCycles_apply]
  simp only [moduleComponent, Cocycle.homOf, Cocycle.mk, DGNatTrans.dgApp_eq_dgClosedHom]

/-- The boundary condition at one object: `d h_x = f_x ≫ b_x`. -/
private theorem boundary_at {f : M ⟶ N} {b : N ⟶ V} {h : DGHom k (-1) M V}
    (boundary : dgDifferential k (-1) h = moduleCycle (f ≫ b)) (x : Cᵒᵖ) :
    δ (-1) 0 (DGFunctor.dgApp k (-1) x h : Cochain _ _ (-1)) =
      Cochain.ofHom (moduleComponent f x ≫ moduleComponent b x) := by
  have e := DGFunctor.dgApp_dgDifferential k h x
  rw [boundary, dgDifferential_linearHomComplex] at e
  rw [← moduleComponent_comp, ← dgApp_moduleCycle]
  exact e.symm

/-- The component at `x`: the mapping-cone descent of `h_x` and `b_x`, after the value
isomorphism of the cone model. -/
private noncomputable def descComponent {f : M ⟶ N} (Q : ModuleConeModel f) (b : N ⟶ V)
    {h : DGHom k (-1) M V} (boundary : dgDifferential k (-1) h = moduleCycle (f ≫ b))
    (x : Cᵒᵖ) : Q.module.toEnrichedFunctor.obj x ⟶ V.toEnrichedFunctor.obj x :=
  (Q.valueIso x).hom ≫ mappingCone.desc (moduleComponent f x)
    (DGFunctor.dgApp k (-1) x h : Cochain _ _ (-1)) (moduleComponent b x) (boundary_at boundary x)

/-- The degree `-1` naturality of `h`, on the shifted block of the cone: the sign `(-1)^p`. -/
private theorem shifted_block (h : DGHom k (-1) M V) {x y : Cᵒᵖ} (p r : ℤ)
    (g : DGHom k p x y) :
    p.negOnePow • ((M.toEnrichedFunctor.dgMap p g : Cochain _ _ p).v (r + 1) (r + p + 1)
        (by omega) ≫
      (DGFunctor.dgApp k (-1) y h : Cochain _ _ (-1)).v (r + p + 1) (r + p) (by omega)) =
    (DGFunctor.dgApp k (-1) x h : Cochain _ _ (-1)).v (r + 1) r (by omega) ≫
      (V.toEnrichedFunctor.dgMap p g : Cochain _ _ p).v r (r + p) rfl := by
  have hn := DGFunctor.dgComp_dgMap_dgApp k h g (rfl : p + -1 = p + -1) (add_comm (-1) p)
  have ha : (p * -1).negOnePow = p.negOnePow := by
    rw [Int.negOnePow_eq_iff]
    exact ⟨-p, by ring⟩
  have hb : (-1 * p).negOnePow = p.negOnePow := by
    rw [Int.negOnePow_eq_iff]
    exact ⟨-p, by ring⟩
  rw [dgComp_linearHomComplex, dgComp_linearHomComplex, smul_smul, ha, hb, Int.units_mul_self,
    one_smul] at hn
  have hv := congrArg (fun z : Cochain _ _ (p + -1) => z.v (r + 1) (r + p) (by omega)) hn
  simp only [Cochain.units_smul_v] at hv
  rw [Cochain.comp_v _ _ _ (r + 1) (r + p + 1) (r + p) (by omega) (by omega),
    Cochain.comp_v _ _ _ (r + 1) r (r + p) (by omega) (by omega)] at hv
  exact hv

/-- The degree-zero naturality of `b`, in one degree. -/
private theorem unshifted_block (b : N ⟶ V) {x y : Cᵒᵖ} (p r : ℤ) (g : DGHom k p x y) :
    (N.toEnrichedFunctor.dgMap p g : Cochain _ _ p).v r (r + p) rfl ≫
        (moduleComponent b y).f (r + p) =
      (moduleComponent b x).f r ≫
        (V.toEnrichedFunctor.dgMap p g : Cochain _ _ p).v r (r + p) rfl := by
  have hb := b.dgComp_dgMap_dgApp g
  rw [dgComp_linearHomComplex, dgComp_linearHomComplex] at hb
  simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul] at hb
  have hv := congrArg (fun z : Cochain _ _ p => z.v r (r + p) rfl) hb
  rw [Cochain.comp_v _ _ _ r (r + p) (r + p) rfl (add_zero _),
    Cochain.comp_v _ _ _ r r (r + p) (add_zero r) rfl] at hv
  simpa only [moduleComponent_f] using hv

private theorem descComponent_naturality {f : M ⟶ N} (Q : ModuleConeModel f) (b : N ⟶ V)
    {h : DGHom k (-1) M V} (boundary : dgDifferential k (-1) h = moduleCycle (f ≫ b))
    {x y : Cᵒᵖ} (p : ℤ) (g : DGHom k p x y) :
    dgComp k (Q.module.toEnrichedFunctor.dgMap p g)
        (Cochain.ofHom (descComponent Q b boundary y) : DGHom k 0 _ _) (add_zero p) =
      dgComp k (Cochain.ofHom (descComponent Q b boundary x) : DGHom k 0 _ _)
        (V.toEnrichedFunctor.dgMap p g) (zero_add p) := by
  rw [dgComp_linearHomComplex, dgComp_linearHomComplex]
  simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul]
  refine Cochain.ext _ _ (fun r q hrq => ?_)
  have hq : q = r + p := by omega
  subst hq
  rw [Cochain.comp_v _ _ _ r (r + p) (r + p) rfl (add_zero _),
    Cochain.comp_v _ _ _ r r (r + p) (add_zero r) rfl, Cochain.ofHom_v, Cochain.ofHom_v]
  simp only [descComponent, HomologicalComplex.comp_f, Category.assoc]
  rw [← Category.assoc, Q.action_eq x y p r g, Category.assoc]
  congr 1
  rw [← Category.id_comp ((mappingCone.desc _ _ _ _).f r),
    ← mappingCone.id_X (moduleComponent f x) r (r + 1) rfl]
  simp only [coneActionDegree, Preadditive.add_comp, Category.assoc, Linear.units_smul_comp,
    mappingCone.inl_v_desc_f, mappingCone.inr_f_desc_f]
  rw [← shifted_block h p r g, unshifted_block b p r g, Linear.comp_units_smul]

/-- The descent map, as a DG natural transformation. -/
private noncomputable def coneDescMap {f : M ⟶ N} (Q : ModuleConeModel f) (b : N ⟶ V)
    {h : DGHom k (-1) M V} (boundary : dgDifferential k (-1) h = moduleCycle (f ≫ b)) :
    Q.module ⟶ V :=
  DGNatTrans.ofDGApp
    (fun x ↦ (Cochain.ofHom (descComponent Q b boundary x) : DGHom k 0 _ _))
    (fun x ↦ by
      rw [mem_dgCycles, dgDifferential_linearHomComplex]
      exact δ_ofHom _)
    (fun p g ↦ descComponent_naturality Q b boundary p g)

private theorem moduleComponent_coneDescMap {f : M ⟶ N} (Q : ModuleConeModel f) (b : N ⟶ V)
    {h : DGHom k (-1) M V} (boundary : dgDifferential k (-1) h = moduleCycle (f ≫ b))
    (x : Cᵒᵖ) :
    moduleComponent (coneDescMap Q b boundary) x = descComponent Q b boundary x := by
  ext1 i
  change ((coneDescMap Q b boundary).dgApp x : Cochain _ _ 0).v i i _ = _
  rw [coneDescMap, DGNatTrans.dgApp_ofDGApp]
  exact Cochain.ofHom_v _ i

namespace WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

/-- The native cone descent has its full degree -1 homotopy block fixed. -/
@[nolint defsWithUnderscore]
public noncomputable def dg_diagram_cone_desc (k : Type u) [Field k] (C : DGCat k)
    (M N V : RightModule k C) (f : M ⟶ N) (Q : ModuleConeModel f) (b : N ⟶ V)
    (h : DGHom k (-1) M V) (boundary : dgDifferential k (-1) h = moduleCycle (f ≫ b)) :
  ModuleConeDescModel f Q b h boundary where
  map := coneDescMap Q b boundary
  normalized x r := by
    rw [moduleComponent_coneDescMap, descComponent, HomologicalComplex.comp_f,
      ← Cochain.ofHom_v (mappingCone.desc _ _ _ _) r, mappingCone.ofHom_desc]

end WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted
