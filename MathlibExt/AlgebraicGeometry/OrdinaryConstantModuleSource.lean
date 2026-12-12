/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.OrdinaryConstantCoefficientModels

/-!
# The ordinary constant-coefficient DG module functor

In degree zero there is exactly one shuffle, and its two projections act identically on a
constant simplicial ring. Thus the degree-zero coefficient map takes composition to the
ordinary product. On each complex this gives the usual scalar action, with zero action in
every other coefficient degree. Restricting an ordinary cochain to integer scalars gives a
natural transformation of these modules because each of its components is linear over the ring.

Sources: Bernhard Keller, *Deriving DG categories*, §§1.2 and 2.1 (DG modules and their maps).
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryConstantCoefficientModels

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open OrdinarySchemeModuleFamilies CochainComplex.HomComplex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance 2000] ModuleCat.instLinear

variable (A : OrdinaryAlgebras) (N : ShuffleAlgebraFunctor ℤ) (C : ConstantRingSource A N)

private abbrev coeffObj := N.functor.obj (constantCoefficients.obj A)

private lemma rawShuffle_zero_zero {k : Type} [CommRing k] (R : CommAlgCat k) (x y : R) :
    rawShuffle ((Functor.const SimplexCategoryᵒᵖ).obj R) 0 0 x y = x * y := by
  classical
  let : Unique (Shuffle 0 0) :=
    { default := ⟨∅, Finset.card_empty⟩
      uniq s := Subtype.ext (Finset.card_eq_zero.mp s.property) }
  have hi : inversions (default : Shuffle 0 0) = 0 := by simp [inversions]
  have h (B : SimplicialAlgebraGeometry.SAlg k) (u v : B.obj (op (SimplexCategory.mk 0))) :
      rawShuffle B 0 0 u v = B.map (leftProjection (default : Shuffle 0 0)).op u *
        B.map (rightProjection (default : Shuffle 0 0)).op v := by
    rw [rawShuffle, Fintype.sum_unique, hi, pow_zero, one_smul]
  exact h ((Functor.const SimplexCategoryᵒᵖ).obj R) x y

private lemma coeff_id (x : (ringCategory A N)ᵒᵖ) :
    C.degree_zero.hom.hom (dgId ℤ x) = 1 := by
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat ℤ))
  rw [dgId_def]
  change C.degree_zero.hom.hom ((MonObj.one (X := (coeffObj A N).X)).f 0 (e.inv 1)) = 1
  rw [← C.coefficient_zero, (N.model _).unit]
  simp [unitScalar, e]

private lemma coeff_comp {x y z : (ringCategory A N)ᵒᵖ}
    (a : DGHom ℤ 0 x y) (b : DGHom ℤ 0 y z) :
    C.degree_zero.hom.hom (dgComp ℤ a b (add_zero 0)) =
      C.degree_zero.hom.hom b * C.degree_zero.hom.hom a := by
  have hop := dgComp_op (C := ringCategory A N) ℤ (X := x.unop) (Y := y.unop) (Z := z.unop)
    a b (add_zero 0)
  simp only [mul_zero, Int.negOnePow_zero, one_smul] at hop
  have hp := (N.model (constantCoefficients.obj A)).product 0 0 b a
  calc
    _ = C.degree_zero.hom.hom
        (dgComp ℤ (X := z.unop) (Y := y.unop) (Z := x.unop) b a (add_zero 0)) :=
      congrArg C.degree_zero.hom.hom hop
    _ = C.degree_zero.hom.hom (multiplyHomogeneous (coeffObj A N) b a (add_zero 0)) := by
      rw [← dgCompMap_tmul, dgCompMap_def]
      rfl
    _ = _ := (C.coefficient_zero _).symm.trans (hp.trans ((rawShuffle_zero_zero A _ _).trans
      (congrArg₂ (· * ·) (C.coefficient_zero b) (C.coefficient_zero a))))

private abbrev restrictZ := ModuleCat.restrictScalars (algebraMap ℤ A)

-- The degree-zero action is a closed cochain: the ordinary differential is A-linear.
private def scalarEnd (F : ModuleComplexes A) (r : A) :
    (integerComplex A).obj F ⟶ (integerComplex A).obj F :=
  (integerComplex A).map (r • 𝟙 F)

private lemma scalarEnd_apply (F : ModuleComplexes A) (r : A) (i : ℤ) (m : F.X i) :
    ((scalarEnd A F r).f i).hom m = r • m := rfl

private def linearOnTerms {X Y : ModuleCat ℤ} (φ : X →+ Y) : X →ₗ[ℤ] Y where
  toFun := φ
  map_add' := φ.map_add
  map_smul' z a := by
    simpa only [Int.cast_id, RingHom.id_apply] using map_intCast_smul φ ℤ ℤ z a

private def actZero (C : ConstantRingSource A N) (F : ModuleComplexes A) :
    (coeffObj A N).X.X 0 →ₗ[ℤ] DGHom ℤ 0 ((integerComplex A).obj F) ((integerComplex A).obj F) :=
  linearOnTerms (X := (coeffObj A N).X.X 0) (Y := (dgHomComplex ℤ _ _).X 0)
    { toFun := fun a => Cochain.ofHom (scalarEnd A F (C.degree_zero.hom.hom a))
      map_zero' := by simp [scalarEnd, integerComplex]
      map_add' := by intro a b; simp [scalarEnd, integerComplex, add_smul] }

private def act (C : ConstantRingSource A N) (F : ModuleComplexes A) (n : ℤ) :
    (coeffObj A N).X.X n →ₗ[ℤ] DGHom ℤ n ((integerComplex A).obj F) ((integerComplex A).obj F) :=
  if h : n = 0 then h ▸ actZero A N C F else 0

private lemma act_zero (F : ModuleComplexes A) (a : (coeffObj A N).X.X 0) :
    act A N C F 0 a = Cochain.ofHom (scalarEnd A F (C.degree_zero.hom.hom a)) := rfl

private lemma coeff_eq_zero (C : ConstantRingSource A N) {n : ℤ} (hn : n ≠ 0)
    (a : (coeffObj A N).X.X n) : a = 0 :=
  @Subsingleton.elim _ (ModuleCat.isZero_iff_subsingleton.1 (C.off_zero n hn)) _ _

set_option maxHeartbeats 600000 in
-- Elaborating the action laws compares the opposite enrichment with its algebra Hom complex.
private def dgModule (C : ConstantRingSource A N) (F : ModuleComplexes A) :
    RightModule ℤ (ringCategory A N) := by
  refine ⟨EnrichedFunctor.ofDGMap (fun _ => (integerComplex A).obj F)
    (fun {_ _} n => act A N C F n) ?_ ?_ ?_⟩
  · intro x y n a
    by_cases hn : n = 0
    · subst n
      rw [coeff_eq_zero A N C (by decide : (0 : ℤ) + 1 ≠ 0) (dgDifferential ℤ 0 a),
        map_zero]
      rw [dgDifferential_linearHomComplex]
      exact (δ_ofHom (scalarEnd A F (C.degree_zero.hom.hom a)) (p := 1)).symm
    · rw [coeff_eq_zero A N C hn a, map_zero, map_zero, map_zero, map_zero]
  · intro x
    change Cochain.ofHom (scalarEnd A F (C.degree_zero.hom.hom (dgId ℤ x))) =
      dgId ℤ ((integerComplex A).obj F)
    rw [coeff_id A N C x, dgId_linearHomComplex]
    simp [scalarEnd]
  · intro x y z p q n a b h
    by_cases hp : p = 0
    · subst p
      by_cases hq : q = 0
      · subst q
        obtain rfl : n = 0 := by omega
        change Cochain.ofHom (scalarEnd A F (C.degree_zero.hom.hom
            (dgComp ℤ (X := x) (Y := y) (Z := z) a b h))) =
          dgComp ℤ (X := (integerComplex A).obj F) (Y := (integerComplex A).obj F)
            (Z := (integerComplex A).obj F)
            (Cochain.ofHom (scalarEnd A F (C.degree_zero.hom.hom a)))
            (Cochain.ofHom (scalarEnd A F (C.degree_zero.hom.hom b))) h
        rw [coeff_comp A N C a b, dgComp_linearHomComplex,
          mul_zero, Int.negOnePow_zero, one_smul, ← Cochain.ofHom_comp]
        congr 1
        ext i m
        change (C.degree_zero.hom.hom b * C.degree_zero.hom.hom a) • (show F.X i from m) =
          C.degree_zero.hom.hom b • C.degree_zero.hom.hom a • (show F.X i from m)
        rw [mul_smul]
      · rw [coeff_eq_zero A N C hq b, dgComp_zero, map_zero, map_zero, dgComp_zero]
    · rw [coeff_eq_zero A N C hp a, zero_dgComp, map_zero, map_zero, zero_dgComp]

private lemma dgModule_zero (F : ModuleComplexes A) {x y : (ringCategory A N)ᵒᵖ}
    (a : DGHom ℤ 0 x y) :
    (dgModule A N C F).toEnrichedFunctor.dgMap 0 a =
      Cochain.ofHom (scalarEnd A F (C.degree_zero.hom.hom a)) := by
  rw [EnrichedFunctor.dgMap_apply]
  exact act_zero A N C F a

private def mapCochain {F G : ModuleComplexes A} (n : ℤ) :
    DGHom ℤ n F G →ₗ[ℤ] DGHom ℤ n ((integerComplex A).obj F) ((integerComplex A).obj G) :=
  linearOnTerms (X := (dgHomComplex ℤ F G).X n) (Y := (dgHomComplex ℤ _ _).X n)
    { toFun := fun f => (f : Cochain F G n).map (restrictZ A)
      map_zero' := Cochain.map_zero _ _ _ _
      map_add' := fun f g => Cochain.map_add f g _ }

private lemma naturalMap {F G : ModuleComplexes A} {n : ℤ} (f : Cochain F G n) :
    DGFunctor.IsNatural (F := dgModule A N C F) (G := dgModule A N C G)
      (fun _ => mapCochain A (F := F) (G := G) n f) := by
  apply DGFunctor.isNatural_def.2
  intro x y p m a h₁ h₂
  by_cases hp : p = 0
  · subst p
    obtain rfl : m = n := by omega
    rw [dgModule_zero, dgModule_zero, zero_mul, Int.negOnePow_zero, one_smul,
      dgComp_linearHomComplex, dgComp_linearHomComplex, zero_mul, mul_zero,
      Int.negOnePow_zero, one_smul, one_smul]
    apply Cochain.ext
    intro i j hij
    rw [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.ofHom_v]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    exact (f.v i j hij).hom.map_smul _ v
  · rw [coeff_eq_zero A N C hp a, map_zero, map_zero, zero_dgComp, dgComp_zero]
    change (0 : Cochain ((integerComplex A).obj F) ((integerComplex A).obj G) m) =
      (p * n).negOnePow • 0
    exact (smul_zero _).symm

private def family {F G : ModuleComplexes A} {n : ℤ} (f : DGHom ℤ n F G) :
    DGFunctor.natTransSubmodule (dgModule A N C F) (dgModule A N C G) n :=
  ⟨fun _ => mapCochain A (F := F) (G := G) n f,
    DGFunctor.mem_natTransSubmodule.2 (naturalMap A N C (F := F) (G := G) f)⟩

private def moduleMap {F G : ModuleComplexes A} (n : ℤ) :
    DGHom ℤ n F G →ₗ[ℤ] DGHom ℤ n (dgModule A N C F) (dgModule A N C G) := by
  let e := DGFunctor.dgHomEquiv ℤ (dgModule A N C F) (dgModule A N C G) n
  apply linearOnTerms (X := (dgHomComplex ℤ F G).X n)
    (Y := (dgHomComplex ℤ (dgModule A N C F) (dgModule A N C G)).X n)
  apply e.symm.toAddMonoidHom.comp
  exact
    { toFun := family A N C (F := F) (G := G)
      map_zero' := Subtype.ext (funext fun _ => (mapCochain A (F := F) (G := G) n).map_zero)
      map_add' := fun f g => Subtype.ext (funext fun _ => (mapCochain A n).map_add f g) }

private lemma moduleMap_app {F G : ModuleComplexes A} {n : ℤ} (f : DGHom ℤ n F G)
    (x : (ringCategory A N)ᵒᵖ) :
    DGFunctor.dgApp ℤ n x (moduleMap A N C (F := F) (G := G) n f) =
      mapCochain A (F := F) (G := G) n f :=
  DGFunctor.dgApp_dgHomEquiv_symm_apply ℤ (family A N C (F := F) (G := G) f) x

private def moduleFunctor (C : ConstantRingSource A N) : letI := moduleDG A
    EnrichedFunctor (Cochains ℤ) (ModuleComplexes A) (RightModule ℤ (ringCategory A N)) := by
  letI := moduleDG A
  refine EnrichedFunctor.ofDGMap (dgModule A N C)
    (fun {F G} n => moduleMap A N C (F := F) (G := G) n) ?_ ?_ ?_
  · intro F G n f
    apply DGFunctor.dgHom_ext
    intro x
    rw [moduleMap_app, DGFunctor.dgApp_dgDifferential, moduleMap_app,
      dgDifferential_linearHomComplex, dgDifferential_linearHomComplex]
    exact (δ_map (K := F) (L := G) (n := n) (m := n + 1) (z := f) (Φ := restrictZ A)).symm
  · intro F
    apply DGFunctor.dgHom_ext
    intro x
    rw [moduleMap_app, DGFunctor.dgApp_dgId, dgId_linearHomComplex, dgId_linearHomComplex]
    change (Cochain.ofHom (𝟙 F)).map (restrictZ A) = Cochain.ofHom (𝟙 ((integerComplex A).obj F))
    rw [Cochain.map_ofHom]
    exact congrArg Cochain.ofHom ((integerComplex A).map_id F)
  · intro F G H p q n f g h
    apply DGFunctor.dgHom_ext
    intro x
    rw [moduleMap_app, DGFunctor.dgApp_dgComp, moduleMap_app, moduleMap_app,
      dgComp_linearHomComplex, dgComp_linearHomComplex]
    change (((p * q).negOnePow • (f : Cochain F G p).comp g h).map (restrictZ A)) =
      (p * q).negOnePow • ((f : Cochain F G p).map (restrictZ A)).comp
        ((g : Cochain G H q).map (restrictZ A)) h
    have hsign (s : ℤˣ) (l : Cochain F H n) : (s • l).map (restrictZ A) =
        s • l.map (restrictZ A) := by
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp [Units.smul_def]
    rw [hsign, Cochain.map_comp]

-- Preserve the 113-character docstring of the promoted declaration verbatim.
set_option linter.style.longLine.maxLineLength 113 in
set_option maxHeartbeats 600000 in
-- Checking the homogeneous formula unfolds both enriched functors and scalar restriction.
/-- Assemble the complete native ordinary-to-DG module comparison with every action and homogeneous map fixed. -/
def ordinary_constant_module_source (A : OrdinaryAlgebras) (N : ShuffleAlgebraFunctor ℤ)
    (C : ConstantRingSource A N) : OrdinaryModuleSource A N C where
  functor := moduleFunctor A N C
  object _ := Iso.refl _
  action F r i m := by
    change (((dgModule A N C F).toEnrichedFunctor.dgMap 0 (scalar A N C r) :
      Cochain _ _ 0).v i i (add_zero i)).hom m = r • (show F.X i from m)
    rw [dgModule_zero, Cochain.ofHom_v]
    exact (scalarEnd_apply A F _ i m).trans
      (congrArg (· • (show F.X i from m)) (Iso.inv_hom_id_apply C.degree_zero r))
  homogeneous F G n p q h f m := by
    rw [EnrichedFunctor.dgMap_apply]
    have he := moduleMap_app A N C (F := F) (G := G) (n := n) f (op PUnit.unit)
    exact congrArg (fun u : Cochain ((integerComplex A).obj F) ((integerComplex A).obj G) n =>
      (u.v p q h).hom m) he

end MathlibExt.AlgebraicGeometry.OrdinaryConstantCoefficientModels
