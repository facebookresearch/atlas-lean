/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.RelativeCupTarget
import MathlibExt.AlgebraicTopology.SingularHomology.Subspace.Basic
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable

/-! # Tests for the two-support relative cup cochain -/

open CategoryTheory Limits Simplicial Opposite HomologicalComplex Convexity
open AlgebraicTopology AlgebraicTopology.RelativeCup AlgebraicTopology.AlexanderWhitney

private abbrev L := TopCat.of ℝ
private abbrev T := TopCat.of (ℝ × ℝ)
private abbrev D : Set L := {0}ᶜ

-- The detector is a degree-one cochain on the actual relative chains of the punctured line.
-- It tests whether a specified endpoint is zero, hence vanishes on every chain off zero.
private lemma detector (i : Fin 2) :
    ∃ a : (relativeChains D).X 1 ⟶ AddCommGrpCat.of ℤ, ∀ τ : (TopCat.toSSet.obj L) _⦋1⦌,
      a (relativeSimplex D τ) =
        if L.toSSetObjEquiv _ τ (StdSimplex.single i) = 0 then 1 else 0 := by
  classical
  let S := ((singularPairShortComplexFunctor AddCommGrpCat.{0} singularIntegralCoefficients.{0}).obj
    (TopPair.ofSubset D)).map (eval _ _ 1)
  have hs : S.ShortExact := (singularPairShortComplex_shortExact _ _ _).map_of_exact _
  let _ : Epi S.g := hs.epi_g
  let v (σ : (TopCat.toSSet.obj L) _⦋1⦌) : ℤ :=
    if L.toSSetObjEquiv _ σ (StdSimplex.single i) = 0 then 1 else 0
  let f : (singularIntegralChainFunctor.obj L).X 1 ⟶ AddCommGrpCat.of ℤ :=
    Sigma.desc (fun σ : (TopCat.toSSet.obj L) _⦋1⦌ =>
    (AddCommGrpCat.uliftZMultiplesAddEquiv (AddCommGrpCat.of ℤ)).symm (v σ))
  have eval (σ : (TopCat.toSSet.obj L) _⦋1⦌) : (AddCommGrpCat.uliftZMultiplesAddEquiv _)
      ((TopCat.toSSet.obj L).ιChainComplex (R := singularIntegralCoefficients) σ ≫ f) = v σ := by
    change (AddCommGrpCat.uliftZMultiplesAddEquiv (AddCommGrpCat.of ℤ))
      (Sigma.ι (fun _ : (TopCat.toSSet.obj L) _⦋1⦌ => singularIntegralCoefficients) σ ≫
        Sigma.desc _) = _
    rw [Sigma.ι_comp_desc, AddEquiv.apply_symm_apply]
  have hz : S.f ≫ f = 0 := by
    let j := TopCat.toSSet.map (subspaceIncl D)
    apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj (TopCat.of D))
      (R := singularIntegralCoefficients)
    intro σ
    apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
    erw [SSet.ι_chainComplexMap_f_assoc _ _ j singularIntegralCoefficients σ f, comp_zero,
      map_zero]
    exact (eval (j.app _ σ)).trans (ite_eq_right (((TopCat.of D).toSSetObjEquiv _ σ)
      (StdSimplex.single i)).property)
  refine ⟨hs.exact.desc f hz, fun τ => ?_⟩
  have he := ConcreteCategory.congr_hom (hs.exact.g_desc f hz)
    ((TopCat.toSSet.obj L).ιChainComplex (R := singularIntegralCoefficients) τ (ULift.up (1 : ℤ)))
  exact he.trans (eval τ)

-- The image lies on x+y=1 and misses the origin. Yet the first projected front edge starts
-- at zero and the second projected back edge ends at zero. Hence these two positive-degree
-- cochains give value one on a chain killed by the ordinary union quotient.
example : ∃ (a b : (relativeChains D).X 1 ⟶ AddCommGrpCat.of ℤ)
    (σ : (TopCat.toSSet.obj T) _⦋2⦌),
    (comparison (awayLeft (0 : L) L) (awayRight (0 : L) L)).f 2
      (smallSimplex (awayLeft (0 : L) L) (awayRight (0 : L) L) σ) = 0 ∧
      localCross (X := L) (Y := L) 0 0 a b (smallSimplex (awayLeft (0 : L) L)
        (awayRight (0 : L) L) σ) = 1 := by
  obtain ⟨a, ha⟩ := detector 0
  obtain ⟨b, hb⟩ := detector 1
  let t (z : StdSimplex ℝ (Fin 3)) := z.weights 1 / 2 + z.weights 2
  let s : C(StdSimplex ℝ (Fin 3), T) := ⟨fun z => (t z, 1 - t z), by dsimp [t]; fun_prop⟩
  let σ := (T.toSSetObjEquiv (op ⦋2⦌)).symm s
  refine ⟨a, b, σ, ?_, ?_⟩
  · rw [comparison_simplex]
    apply relativeSimplex_eq_zero_of_range_subset
    rw [away_union]
    rintro _ ⟨z, rfl⟩ h
    change (t z, 1 - t z) = (0, 0) at h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change t z = 0 at hx
    change 1 - t z = 0 at hy
    linarith
  · rw [localCross_apply_simplex, ha, hb]
    change (if t (StdSimplex.map (frontInclusion 1 1 2 rfl) (StdSimplex.single 0)) = 0 then
      (1 : ℤ) else 0) * (if 1 - t (StdSimplex.map (backInclusion 1 1 2 rfl)
        (StdSimplex.single 1)) = 0 then 1 else 0) = 1
    rw [StdSimplex.map_single, StdSimplex.map_single]
    change (if t (StdSimplex.single 0) = 0 then (1 : ℤ) else 0) *
      (if 1 - t (StdSimplex.single 2) = 0 then 1 else 0) = 1
    norm_num [t, Finsupp.single_apply]

-- The target comparison applies to the open punctured-coordinate cover of a product of
-- Euclidean spaces, including the integral degree a+b used for the local cross product.
example (a b : ℕ) :
    let X := TopCat.of (Fin a → ℝ)
    let Y := TopCat.of (Fin b → ℝ)
    let A := awayLeft (0 : X) Y
    let B := awayRight (0 : Y) X
    let f := (homCochainComplexFunctor AddCommGrpCat (AddCommGrpCat.of ℤ)).map (comparison A B).op
    IsIso (homologyMap f (a + b)) ∧ A ∪ B = ({(0, 0)}ᶜ : Set (X × Y)) := by
  intro X Y A B f
  have hA : IsOpen A := isClosed_singleton.isOpen_compl.preimage continuous_fst
  have hB : IsOpen B := isClosed_singleton.isOpen_compl.preimage continuous_snd
  exact ⟨isIso_cohomology_comparison A B hA hB _ _, away_union (0 : X) (0 : Y)⟩
