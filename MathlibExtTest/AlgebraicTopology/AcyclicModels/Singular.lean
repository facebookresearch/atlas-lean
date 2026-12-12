/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.AcyclicModels.Singular
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-! # Testing acyclic models on genuine singular chains and the positive-degree obstruction -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology AlgebraicTopology.AcyclicModels
open HomologicalComplex
open scoped Simplicial unitInterval

namespace AcyclicModelsTest

private abbrev C := ModuleCat.{0} ℤ
private abbrev coeff := ModuleCat.of ℤ ℤ
private abbrev S := singular ℤ
private abbrev line := TopCat.of ℝ
private abbrev fixedChains := (Functor.const TopCat.{0}).obj (S.obj line)

private def endpoint (r : ℝ) : S ⟶ fixedChains where
  app X := S.map (TopCat.const (X := X) (Y := line) r)
  naturality X Y f := by
    change S.map f ≫ S.map (TopCat.const (X := Y) (Y := line) r) =
      S.map (TopCat.const (X := X) (Y := line) r) ≫ 𝟙 _
    rw [← S.map_comp, Category.comp_id]; rfl

private lemma endpoints_h0 : Functor.whiskerRight (endpoint 0) (homologyFunctor _ _ 0) =
    Functor.whiskerRight (endpoint 1) (homologyFunctor _ _ 0) := by
  apply NatTrans.ext; funext X
  let h : TopCat.Homotopy (TopCat.const (X := X) (Y := line) 0)
      (TopCat.const (X := X) (Y := line) 1) :=
    { toFun := fun p => (p.1 : ℝ)
      continuous_toFun := continuous_subtype_val.comp continuous_fst
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  exact singularHomology_map_eq_of_homotopy C h coeff 0

-- A coordinate functional distinguishes the two chains before quotienting by boundaries.
private lemma endpoint_chains_ne : ((endpoint 0).app (TopCat.of Unit)).f 0 ≠
    ((endpoint 1).app (TopCat.of Unit)).f 0 := by
  intro same
  let P := TopCat.of Unit
  let v := (TopCat.toSSetObj₀Equiv (X := P)).symm ()
  let gen := (TopCat.toSSet.obj P).ιChainComplex (R := coeff) v
  let read : ((TopCat.toSSet.obj line).chainComplex coeff).X 0 ⟶ coeff :=
    Sigma.desc fun j : (TopCat.toSSet.obj line) _⦋0⦌ =>
      if TopCat.toSSetObj₀Equiv (X := line) j = (0 : ℝ) then 𝟙 coeff else 0
  have atEnd (r : ℝ) : gen ≫ ((endpoint r).app P).f 0 ≫ read =
      (if r = 0 then 𝟙 coeff else 0) := by
    rw [show gen ≫ ((endpoint r).app P).f 0 ≫ read = _ from SSet.ι_chainComplexMap_f_assoc
      (TopCat.toSSet.obj P) (TopCat.toSSet.obj line)
      (TopCat.toSSet.map (TopCat.const (X := P) (Y := line) r)) coeff v read]
    change Sigma.ι _ _ ≫ Sigma.desc _ = _
    rw [Sigma.ι_comp_desc]; rfl
  have eq := congrArg (fun m => gen ≫ m ≫ read) same
  have e := (atEnd 0).symm.trans (eq.trans (atEnd 1))
  norm_num at e
  have bad := ConcreteCategory.congr_hom e (1 : ℤ); exact (by decide : (1 : ℤ) ≠ 0) bad

-- The same homotopy operator works naturally in X: equality of the two H₀ maps
-- does not mean that the chain maps agree, even in chain degree zero.
example : (∃ h : Homotopy (diagramMap (endpoint 0)) (diagramMap (endpoint 1)),
    ∀ (X Y : TopCat.{0}) (f : X ⟶ Y) (n : ℕ),
      (S.map f).f n ≫ (atObject h Y).hom n (n + 1) =
        (atObject h X).hom n (n + 1) ≫ (fixedChains.map f).f (n + 1)) ∧
    ((endpoint 0).app (TopCat.of Unit)).f 0 ≠ ((endpoint 1).app (TopCat.of Unit)).f 0 := by
  have h := (comparison (F := S) (G := fixedChains) (singularBasis ℤ)
    (fun _ _ k => isZero_singularHomology_of_contractible C coeff (k + 1) (Nat.succ_ne_zero k) ℝ)
    (Functor.whiskerRight (endpoint 1) (homologyFunctor _ _ 0))).2 _ _ endpoints_h0 rfl
  refine ⟨⟨h.some, fun _ _ f n => ?_⟩, endpoint_chains_ne⟩
  simp only [atObject_hom]; exact (h.some.hom n (n + 1)).naturality f

-- Prescribe a genuinely nonidentity H₀ operation. On the point the chain lift
-- must send the class corresponding to 2 to the class corresponding to 6.
example : let P := TopCat.of PUnit.{1}
    let e := singularHomologyPUnitZeroIso C coeff
    ∃ f : S ⟶ S, e.hom (homologyMap (f.app P) 0 (e.inv (2 : ℤ))) = (6 : ℤ) := by
  intro P e
  let φ : zeroHomology S ⟶ zeroHomology S := (3 : ℤ) • 𝟙 _
  obtain ⟨f, hf⟩ := (singular_comparison ℤ φ).1
  refine ⟨f, ?_⟩
  have eq := ConcreteCategory.congr_hom (NatTrans.congr_app hf P) (e.inv (2 : ℤ))
  change homologyMap (f.app P) 0 _ = _ at eq
  rw [eq]; change e.hom ((3 : ℤ) • e.inv (2 : ℤ)) = _
  rw [map_zsmul]; have h : e.hom (e.inv (2 : ℤ)) = 2 :=
    ConcreteCategory.congr_hom e.inv_hom_id (2 : ℤ)
  rw [h]; decide

-- H₀ alone cannot classify maps without positive acyclicity: the identity and
-- zero on ℤ concentrated in degree one agree on H₀ and disagree on H₁.
private abbrev K := (single C (ComplexShape.down ℕ) 1).obj coeff
private abbrev D := (Functor.const (Discrete Unit)).obj K

example : Functor.whiskerRight (𝟙 D) (homologyFunctor _ _ 0) =
    Functor.whiskerRight (0 : D ⟶ D) (homologyFunctor _ _ 0) ∧
    ¬ Nonempty (Homotopy (diagramMap (𝟙 D)) (diagramMap (0 : D ⟶ D))) := by
  constructor
  · apply NatTrans.ext; funext x
    exact (isZero_single_obj_homology (ComplexShape.down ℕ) 1 coeff 0 (by decide)).eq_of_src _ _
  · rintro ⟨h⟩; have a := (atObject h (Discrete.mk ())).homologyMap_eq 1
    change homologyMap (𝟙 K) 1 = homologyMap (0 : K ⟶ K) 1 at a
    rw [homologyMap_id, homologyMap_zero] at a
    have hz := (IsZero.iff_id_eq_zero _).mpr a
    have e := singleObjHomologySelfIso (ComplexShape.down ℕ) 1 coeff
    have ss := ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso e.symm)
    exact (by decide : (0 : ℤ) ≠ 1) (ss.elim 0 1)

end AcyclicModelsTest
