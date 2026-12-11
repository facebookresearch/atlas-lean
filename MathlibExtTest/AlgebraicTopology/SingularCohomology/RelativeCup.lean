/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.RelativeCup
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Category.Grp.Abelian

/-! # Tests for descent of the relative cup and local cross product -/

open CategoryTheory Limits AlgebraicTopology HomologicalComplex Opposite
open AlgebraicTopology.RelativeCup
open scoped Simplicial TensorProduct

private abbrev pt := TopCat.of Unit
private abbrev D : Set pt := {()}ᶜ
private abbrev G := AddCommGrpCat.of ℤ
private noncomputable abbrev K := cochains (relativeChains D) G

-- The punctured pair of a point has a degree-zero integral cocycle taking value one at its vertex.
set_option backward.isDefEq.respectTransparency false in
private lemma pointCycle : ∃ a : K.cycles 0, ∀ σ : (TopCat.toSSet.obj pt) _⦋0⦌,
    (show (relativeChains D).X 0 ⟶ G from K.iCycles 0 a) (relativeSimplex D σ) = 1 := by
  let P := TopPair.ofSubset (X := pt) D
  have : IsEmpty P.snd := ⟨fun z => z.property (Subsingleton.elim _ _)⟩
  let Q := relativeSingularChainQuotient AddCommGrpCat.{0} singularIntegralCoefficients.{0} P
  have : IsIso Q := isIso_singularPairShortComplex_g_of_isEmpty ..
  let e := asIso Q
  let S := TopCat.toSSet.obj pt
  let ε : (singularIntegralChainFunctor.obj pt).X 0 ⟶ G :=
    SSet.π₀.fromChainComplexXZero S singularIntegralCoefficients ≫
      Sigma.desc (fun _ => (AddCommGrpCat.uliftZMultiplesAddEquiv G).symm 1)
  let v := e.inv.f 0 ≫ ε
  have h₀ : (singularIntegralChainFunctor.obj pt).d 1 0 ≫ ε = 0 := by
    exact (SSet.π₀.d_fromChainComplexXZero_assoc S singularIntegralCoefficients 1 _).trans
      zero_comp
  have closed : (K.d 0 1) v = 0 := by
    change (relativeChains D).d 1 0 ≫ e.inv.f 0 ≫ ε = 0
    rw [← Category.assoc, ← e.inv.comm, Category.assoc]
    exact (congrArg (fun k : (singularIntegralChainFunctor.obj pt).X 1 ⟶ G =>
      e.inv.f 1 ≫ k) h₀).trans comp_zero
  have hv : v ∈ (K.sc 0).g.hom.ker := by
    change K.d 0 ((ComplexShape.up ℕ).next 0) v = 0
    rw [show (ComplexShape.up ℕ).next 0 = 1 by simp]
    exact closed
  let a := (K.sc 0).abCyclesIso.inv ⟨v, hv⟩
  refine ⟨a, fun σ => ?_⟩
  have he : K.iCycles 0 a = v := (K.sc 0).abCyclesIso_inv_apply_iCycles _
  rw [he]
  let s := S.ιChainComplex (R := singularIntegralCoefficients) σ
  have cancel : Q.f 0 ≫ e.inv.f 0 = 𝟙 _ := (eval _ _ 0).congr_map e.hom_inv_id
  change (AddCommGrpCat.uliftZMultiplesAddEquiv G) (s ≫ Q.f 0 ≫ e.inv.f 0 ≫ ε) = 1
  rw [← Category.assoc (Q.f 0), cancel, Category.id_comp]
  change (AddCommGrpCat.uliftZMultiplesAddEquiv G)
    (S.ιChainComplex σ ≫ SSet.π₀.fromChainComplexXZero S singularIntegralCoefficients ≫ _) = 1
  rw [SSet.π₀.comp_fromChainComplexXZero_assoc, Sigma.ι_comp_desc, AddEquiv.apply_symm_apply]

-- Nonzero output in actual cohomology, not just a nonzero product cochain: at a pair of
-- points the two augmentation-one cocycles have a product of value one, with no boundaries
-- in degree zero to kill it.
set_option backward.isDefEq.respectTransparency false in
example : ∃ a : relativeH D G 0, localCrossOnCohomology (X := pt) (Y := pt) (R := ℤ) () ()
    isClosed_singleton isClosed_singleton 0 0 (a ⊗ₜ[ℤ] a) ≠ 0 := by
  obtain ⟨a, ha⟩ := pointCycle
  let A := awayLeft (X := pt) () pt
  let B := awayRight (Y := pt) () pt
  let T := cochains (smallRelativeChains A B) G
  obtain ⟨z, hi, hz⟩ := localCrossOnCohomology_representative (X := pt) (Y := pt) () ()
    isClosed_singleton isClosed_singleton a a
  refine ⟨K.homologyπ 0 a, fun h => ?_⟩
  have hz₀ : T.homologyπ 0 z = 0 := hz.trans ((congrArg _ h).trans (map_zero _))
  have z₀ : z = 0 := (ConcreteCategory.bijective_of_isIso (T.homologyπ 0)).injective
    (hz₀.trans (map_zero _).symm)
  let σ : (TopCat.toSSet.obj (TopCat.of (pt × pt))) _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm ((), ())
  have hv := congrArg (fun c : (smallRelativeChains A B).X 0 ⟶ G => c (smallSimplex A B σ)) hi
  have hc := localCross_apply_simplex (X := pt) (Y := pt) (p := 0) (q := 0) () ()
    (K.iCycles 0 a) (K.iCycles 0 a) σ
  dsimp only at hc
  rw [ha, ha, one_mul] at hc
  have h01 := hv.trans hc
  rw [z₀, map_zero] at h01
  exact Int.zero_ne_one h01

-- Altering both positive-degree inputs by boundaries does not alter the output class.
example {X : TopCat} (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (a : (cochains (relativeChains A) G).cycles 2) (b : (cochains (relativeChains B) G).cycles 4)
    (u : (cochains (relativeChains A) G).X 1) (v : (cochains (relativeChains B) G).X 3) :
    let L := cochains (relativeChains A) G
    let M := cochains (relativeChains B) G
    let prod := cupOnCohomology (R := ℤ) A B hA hB 2 4
    let C := cochains (smallRelativeChains A B) G
    let res := homologyMap ((homCochainComplexFunctor AddCommGrpCat G).map (comparison A B).op) 6
    ∃ z : C.cycles 6,
      C.iCycles 6 z = cup A B (L.iCycles 2 (a + L.toCycles 1 2 u))
        (M.iCycles 4 (b + M.toCycles 3 4 v)) ∧
      C.homologyπ 6 z = res (prod (L.homologyπ 2 a ⊗ₜ[ℤ] M.homologyπ 4 b)) := by
  intro L M prod C res
  obtain ⟨z, hi, hz⟩ := cupOnCohomology_representative A B hA hB (a + L.toCycles 1 2 u)
    (b + M.toCycles 3 4 v)
  refine ⟨z, hi, hz.trans ?_⟩
  have h₁ := ConcreteCategory.congr_hom (L.toCycles_comp_homologyπ 1 2) u
  have h₂ := ConcreteCategory.congr_hom (M.toCycles_comp_homologyπ 3 4) v
  change L.homologyπ 2 (L.toCycles 1 2 u) = 0 at h₁
  change M.homologyπ 4 (M.toCycles 3 4 v) = 0 at h₂
  exact congrArg (fun t => res (prod t)) (congrArg₂ (TensorProduct.tmul ℤ)
    ((map_add _ _ _).trans (by rw [h₁, add_zero]))
    ((map_add _ _ _).trans (by rw [h₂, add_zero])))
