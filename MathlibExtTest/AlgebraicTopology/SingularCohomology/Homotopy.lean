/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.Homotopy
import Mathlib.Data.ZMod.Basic

/-! # Relative cochain homotopies on a cylinder with its zero section -/

open AlgebraicTopology CategoryTheory Limits Opposite HomologicalComplex

noncomputable section

private abbrev K : TopPair.{0} ⥤ ChainComplex AddCommGrpCat.{0} ℕ :=
  relativeSingularChainFunctor _ singularIntegralCoefficients.{0}
private abbrev D (G : AddCommGrpCat.{0}) := K.op ⋙ homCochainComplexFunctor AddCommGrpCat G

private def cylinder (A : TopCat.{0}) : TopPair.{0} :=
  TopPair.of (TopCat.ofHom ⟨fun a : A => (a, (0 : ℝ)), continuous_id.prodMk continuous_const⟩)
    (isEmbedding_prodMkLeft (0 : ℝ))

private def project (A : TopCat.{0}) : (cylinder A).fst ⟶ (cylinder A).snd :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

private def collapse (A : TopCat.{0}) : cylinder A ⟶ cylinder A :=
  TopPair.ofHom (project A ≫ (cylinder A).map) (𝟙 _) rfl

private def compress (A : TopCat.{0}) : TopPair.Homotopy (𝟙 (cylinder A)) (collapse A) where
  fst :=
    { toFun := fun z : unitInterval × (A × ℝ) => (z.2.1, (1 - (z.1 : ℝ)) * z.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => Prod.ext rfl (by change (1 - (0 : ℝ)) * x.2 = x.2; simp)
      map_one_left := fun x => Prod.ext rfl (by change (1 - (1 : ℝ)) * x.2 = 0; simp) }
  snd := TopCat.Homotopy.refl (𝟙 _)
  w := by
    ext x : 1
    exact Prod.ext rfl (mul_zero _)

-- Compression fixes all of A × {0}. It contracts the relative cochains, even when A is nonempty
-- and disconnected and neither space in the pair is contractible.
example (A : TopCat.{0}) (G : AddCommGrpCat.{0}) (n : ℕ) :
    IsZero (((D G).obj (op (cylinder A))).homology n) := by
  let P := cylinder A
  let L := (D G).obj (op P)
  have h := relativeSingularCochainNullHomotopy G (compress A) (project A) rfl
  have f : (D G).map (𝟙 P).op = 𝟙 L := (D G).map_id _
  rw [IsZero.iff_id_eq_zero]
  calc
    𝟙 (L.homology n) = homologyMap ((D G).map (𝟙 P).op) n := by rw [f, homologyMap_id]
    _ = homologyMap (0 : L ⟶ L) n := h.homologyMap_eq n
    _ = 0 := homologyMap_zero _ _ _

-- A relative two-cocycle has a concrete degree-one primitive modulo the collapsed pullback.
-- On a relative edge this primitive is the cochain evaluated on its relative prism.
example (A : TopCat.{0}) :
    let P := cylinder A
    let G := AddCommGrpCat.of (ZMod 5)
    let L := (D G).obj (op P)
    ∀ z : L.X 2, L.d 2 3 z = 0 →
      ∃ t : L.X 1, L.d 1 2 t = z - ((D G).map (collapse A).op).f 2 z ∧
        ∀ x : (K.obj P).X 1, (show (K.obj P).X 1 ⟶ G from t) x =
          let prism := relativeSingularChainMapHomotopy singularIntegralCoefficients (compress A)
          (show (K.obj P).X 2 ⟶ G from z) (prism.hom 1 2 x) := by
  intro P G L z hz
  let H := relativeSingularCochainHomotopy G (compress A)
  refine ⟨H.hom 2 1 z, ?_, fun _ => rfl⟩
  have e := (relativeSingularCochainHomotopy_cocycle G (compress A) 1 z hz).symm
  have hi : (D G).map (𝟙 P).op = 𝟙 L := (D G).map_id _
  exact e.trans (congrArg (· - ((D G).map (collapse A).op).f 2 z)
    (congrArg (fun k : L ⟶ L => k.f 2 z) hi))

-- The zero-degree assertion is equality of cochains before taking cohomology.
example (A : TopCat.{0}) (G : AddCommGrpCat.{0}) :
    let L := (D G).obj (op (cylinder A))
    ∀ z : L.X 0, L.d 0 1 z = 0 → z = ((D G).map (collapse A).op).f 0 z := by
  intro L z hz
  have e := relativeSingularCochainHomotopy_zeroCocycle G (compress A) z hz
  have hi : (D G).map (𝟙 (cylinder A)).op = 𝟙 L := (D G).map_id _
  exact (congrArg (fun k : L ⟶ L => k.f 0 z) hi).symm.trans e

-- With relative zero-chains as coefficients, the identity zero-cochain detects the prism sign:
-- applying the prism to its coboundary recovers the identity, not its negative.
example (A : TopCat.{0}) :
    let P := cylinder A
    let G := (K.obj P).X 0
    let L := (D G).obj (op P)
    let z : L.X 0 := (𝟙 G : G ⟶ G)
    (relativeSingularCochainHomotopy G (compress A)).hom 1 0 (L.d 0 1 z) = z := by
  intro P G L z
  have hi : (D G).map (𝟙 P).op = 𝟙 L := (D G).map_id _
  have hc : (D G).map (collapse A).op = 0 :=
    relativeSingularCochainPullback_zero_of_factors G (project A) rfl
  let eval (k : L ⟶ L) := k.f 0 z
  exact (relativeSingularCochainHomotopy_d_zero G (compress A) z).trans
    ((congrArg₂ (· - ·) (congrArg eval hi) (congrArg eval hc)).trans (sub_zero z))

-- Pullback along a pair homotopy equivalence commutes with reducing integral coefficients mod 5.
example {P Q : TopPair.{0}} (e : TopPair.HomotopyEquiv P Q) (n : ℕ) :
    let u := AddCommGrpCat.ofHom (Int.castAddHom (ZMod 5))
    let H (T : TopPair.{0}) := homCochainComplexHomologyFunctor AddCommGrpCat (K.obj T) n
    (H Q).map u ≫ homologyMap ((D (AddCommGrpCat.of (ZMod 5))).map e.hom.op) n =
      homologyMap ((D (AddCommGrpCat.of ℤ)).map e.hom.op) n ≫ (H P).map u := by
  intro u H
  have w := (relativeSingularCohomologyHomotopyEquiv e n).hom.naturality u
  simp only [relativeSingularCohomologyHomotopyEquiv_hom_app] at w
  exact w
