/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
import Mathlib.AlgebraicTopology.DoldKan.Normalized

/-!
# Moore normalization of the constant simplicial algebra of an ordinary algebra

For a commutative ring `k`, a commutative `k`-algebra `A` and a shuffle algebra functor `N`, the
normalized DG algebra of the constant simplicial algebra on `A` is `A` in degree zero, through
the Moore coefficient map, and zero in every other degree (`classical_ordinary_coefficient_source`).

All face maps of a constant simplicial algebra are identities, so a positive Moore chain term
vanishes: its inclusion is killed by an identity face. In degree zero the Moore inclusion is the
top subobject. Extending the chain complex to cochains adds zeroes in positive degrees. This is
the argument of `MathlibExt.AlgebraicGeometry.OrdinaryConstantCoefficientModels`, there for
`ℤ`-algebras, over an arbitrary commutative base ring.
-/

@[expose] public noncomputable section

open _root_.AlgebraicTopology _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

/-- Normalize N(const A) by its actual Moore coefficient projection in every degree. -/
def classical_ordinary_coefficient_source (k : Type u) [CommRing k]
    (N : ShuffleAlgebraFunctor k) (A : CommAlgCat.{u} k) : OrdinaryCoefficientSource N A := by
  let M := ordinaryAlgebras.obj A
  let X := M ⋙ toModules k
  let e := (N.model M).complexIso
  let ev (n : ℤ) := (HomologicalComplex.eval (ModuleCat k) (.up ℤ) n).mapIso e
  let top := asIso (⊤ : Subobject (X.obj (op ⦋0⦌))).arrow
  let z : (normalizedChain M).X 0 ≅ X.obj (op ⦋0⦌) := top
  refine { degreeZero := (ev 0 ≪≫ normalizedDegreeIso M 0 ≪≫ z).toLinearEquiv,
           degreeZero_eq := ?_, otherDegrees := ?_ }
  · intro a
    rfl
  · intro i hi
    apply IsZero.of_iso _ (ev i)
    cases i with
    | ofNat n =>
      apply (normalizedChain M).isZero_extend_X (ComplexShape.embeddingUpIntLE 0)
      intro j
      simp only [ComplexShape.embeddingUpIntLE_f]
      change 0 - (j : ℤ) ≠ (n : ℤ)
      have hn : n ≠ 0 := by
        intro h
        subst h
        exact hi rfl
      omega
    | negSucc n =>
      apply IsZero.of_iso _ (normalizedDegreeIso M (n + 1))
      let ι := (NormalizedMooreComplex.objX X (n + 1)).arrow
      have hh := DoldKan.HigherFacesVanish.inclusionOfMooreComplexMap (X := X) n
        (0 : Fin (n + 1)) (by simp)
      have hface : SimplicialObject.δ X (0 : Fin (n + 1)).succ = 𝟙 _ := by
        change (toModules k).map (𝟙 A) = 𝟙 _
        exact (toModules k).map_id _
      rw [hface] at hh
      have hι : ι = 0 := ((Category.comp_id ι).symm).trans hh
      have : Mono ι := inferInstanceAs (Mono (NormalizedMooreComplex.objX X (n + 1)).arrow)
      exact IsZero.of_mono_eq_zero ι hι
