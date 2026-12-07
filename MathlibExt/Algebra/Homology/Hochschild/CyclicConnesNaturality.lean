/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesHomotopy
public import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Tactic

/-!
# Actual algebra-map naturality of the cyclic-Connes comparison

Unital algebra maps preserve the original cyclic operators and unit contraction.
The comparison maps and their two homotopies are natural in these actual maps.
The alternating map is the fully faithful descent of the existing native lifted
cyclic bicomplex map; no tensor action or cyclic differential is reconstructed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory HomologicalComplex HomologicalComplex₂
open scoped TensorProduct

universe u v

namespace ModuleCat.Algebra.Hochschild.CyclicConnes

variable (k : Type u) [CommRing k]
  {A B : Type v} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
local notation "c" => ComplexShape.down ℕ

/-- The actual native word map. -/
abbrev levelMap (g : A →ₐ[k] B) (n : ℕ) :
    NonUnital.chainLevel k A A n ⟶ NonUnital.chainLevel k B B n :=
  ModuleCat.ofHom (TensorPower.consLevelMap g.toLinearMap n)

/-- The regular mixed map uses the existing word boundary and Connes naturality. -/
def regularAlgebraMap (g : A →ₐ[k] B) : regularMixed k A ⟶ regularMixed k B where
  underlying :=
    { f := levelMap k g
      comm' := by
        intro i j hij
        change j + 1 = i at hij
        subst i
        apply ModuleCat.hom_ext
        exact (NonUnital.bComplex_d_natural g.toNonUnitalAlgHom j).symm }
  comm_B' n := by
    apply ModuleCat.hom_ext
    simp only [regularMixed, MixedComplex.ofBoundaryHomotopy_B,
      NonUnital.connesBoundaryHomotopy_hom]
    exact (NonUnital.connesBoundary_naturality g.toNonUnitalAlgHom g.map_one n).symm

/-- The alternating bicomplex map is the native map descended along the
fully faithful common-world universe-lift functor. -/
def alternatingBicomplexMap (g : A →ₐ[k] B) :
    NonUnital.cyclicBicomplex k A ⟶ NonUnital.cyclicBicomplex k B :=
  let U := ((ModuleCat.uliftFunctor.{v, max u v} k).mapHomologicalComplex c).mapHomologicalComplex c
  U.preimage (NonUnital.cyclicBicomplexMap g.toNonUnitalAlgHom)

/-- Descent keeps exactly the native level-map component. -/
theorem alternatingBicomplexMap_f_f (g : A →ₐ[k] B) (p q : ℕ) :
    ((alternatingBicomplexMap k g).f p).f q = levelMap k g q := by
  let U := ModuleCat.uliftFunctor.{v, max u v} k
  let U₂ := (U.mapHomologicalComplex c).mapHomologicalComplex c
  have h := congrArg (fun f => (f.f p).f q)
    (U₂.map_preimage (NonUnital.cyclicBicomplexMap g.toNonUnitalAlgHom))
  change U.map (((alternatingBicomplexMap k g).f p).f q) =
    NonUnital.levelMapLift g.toLinearMap q at h
  apply U.map_injective
  rw [h]
  apply ModuleCat.hom_ext
  ext x
  cases x
  rfl

/-- The native alternating total map in the same original module world. -/
def alternatingAlgebraMap (g : A →ₐ[k] B) :
    alternatingTotal k A ⟶ alternatingTotal k B :=
  total.map (alternatingBicomplexMap k g) c

/-- The actual regular Connes total map. -/
def regularTotalMap (g : A →ₐ[k] B) :
    regularTotal k A ⟶ regularTotal k B :=
  (MixedComplex.connesTotalFunctor (C := ModuleCat.{max u v} k)).map (regularAlgebraMap k g)

/-- The original unit contraction is natural on each actual tensor word. -/
@[reassoc]
theorem s_naturality (g : A →ₐ[k] B) (n : ℕ) :
    levelMap k g n ≫ s k B n = s k A n ≫ levelMap k g (n + 1) := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m x
  simp only [s, contraction, Homotopy.contractionComponent,
    NonUnital.bPrimeContractionOfLeftUnit_hom,
    NonUnital.extraDegeneracyWith_tprod, levelMap,
    TensorPower.consLevelMap, TensorProduct.map_tmul, PiTensorProduct.map_tprod,
    g.map_one, ModuleCat.hom_comp, LinearMap.comp_apply]
  congr 2
  funext i
  cases i using Fin.cases <;> rfl

/-- The original norm map is natural, independently of the contraction. -/
@[reassoc]
theorem N_naturality (g : A →ₐ[k] B) (n : ℕ) :
    levelMap k g n ≫ N k B n = N k A n ≫ levelMap k g n := by
  apply ModuleCat.hom_ext
  ext x
  exact (TensorPower.consNorm_natural g.toLinearMap n x).symm

/-- One-minus-cyclic is natural through the original signed cyclic operator. -/
@[reassoc]
theorem a_naturality (g : A →ₐ[k] B) (n : ℕ) :
    levelMap k g n ≫ a k B n = a k A n ≫ levelMap k g n := by
  apply ModuleCat.hom_ext
  ext x
  simp only [a, NonUnital.oneSubCyclicChainMap_f, ModuleCat.hom_comp,
    ModuleCat.hom_sub, ModuleCat.hom_id, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.id_apply, map_sub]
  exact congrArg (fun y => (levelMap k g n).hom x - y)
    (DFunLike.congr_fun (TensorPower.consCyclicOperator_natural g.toLinearMap n) x).symm

/-- The actual alternating map preserves every original cyclic coprojection. -/
@[reassoc]
theorem cyclicι_naturality (g : A →ₐ[k] B) (p n j : ℕ) (h : p + n = j) :
    cyclicι k A p n j h ≫ (alternatingAlgebraMap k g).f j =
      levelMap k g n ≫ cyclicι k B p n j h := by
  rw [cyclicι, alternatingAlgebraMap, ιTotal_map, alternatingBicomplexMap_f_f]
  rfl

/-- The actual mixed map preserves every original regular Connes coprojection. -/
@[reassoc]
theorem connesι_naturality (g : A →ₐ[k] B) (p n j : ℕ) (h : 2 * p + n = j) :
    connesι k A p n j h ≫ (regularTotalMap k g).f j =
      levelMap k g n ≫ connesι k B p n j h := by
  exact (regularMixed k A).connesSummandι_naturality (regularAlgebraMap k g)
    p n (n + p) j rfl (by omega)

/-- The actual projection is natural in unital algebra maps. -/
@[reassoc]
theorem projection_naturality (g : A →ₐ[k] B) :
    alternatingAlgebraMap k g ≫ projection k B =
      projection k A ≫ regularTotalMap k g := by
  apply HomologicalComplex.Hom.ext
  funext j
  apply total.hom_ext
  intro p q hpq
  simp only [HomologicalComplex.comp_f, Category.assoc]
  rw [cyclicι_naturality_assoc, cyclicι_projection, cyclicι_projection_assoc]
  by_cases he : p % 2 = 0
  · simp only [projectionCell, dif_pos he]
    rw [connesι_naturality]
  · simp only [projectionCell, dif_neg he, Category.assoc]
    rw [s_naturality_assoc, a_naturality_assoc, connesι_naturality]

/-- The actual reverse map is natural with the same unit and norm corrections. -/
@[reassoc]
theorem inclusion_naturality (g : A →ₐ[k] B) :
    regularTotalMap k g ≫ inclusion k B =
      inclusion k A ≫ alternatingAlgebraMap k g := by
  apply HomologicalComplex.Hom.ext
  funext j
  apply connes_hom_ext k A
  intro p n hpn
  simp only [HomologicalComplex.comp_f, Category.assoc]
  rw [connesι_naturality_assoc, connesι_inclusion, connesι_inclusion_assoc]
  cases p <;> simp only [inclusionOriginal, Preadditive.comp_add,
    Preadditive.add_comp, Category.assoc, cyclicι_naturality]
  rw [N_naturality_assoc, s_naturality_assoc, cyclicι_naturality]

/-- The earned homology comparison is natural through the actual projection map. -/
@[reassoc]
theorem comparisonHomology_naturality (g : A →ₐ[k] B) (n : ℕ) :
    HomologicalComplex.homologyMap (alternatingAlgebraMap k g) n ≫
        ((comparisonHomotopyEquiv k B).toHomologyIso n).hom =
      ((comparisonHomotopyEquiv k A).toHomologyIso n).hom ≫
        HomologicalComplex.homologyMap (regularTotalMap k g) n := by
  exact congrArg (fun f => HomologicalComplex.homologyMap f n)
    (projection_naturality k g)

end ModuleCat.Algebra.Hochschild.CyclicConnes
