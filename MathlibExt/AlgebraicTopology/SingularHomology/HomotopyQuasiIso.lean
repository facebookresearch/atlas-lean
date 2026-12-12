/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.Reduced
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomology
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Quasi-isomorphisms of singular chain complexes

* `AlgebraicTopology.quasiIso_singularChainMap_of_homotopyEquiv`: a homotopy equivalence induces a
  quasi-isomorphism of singular chain complexes.
* `AlgebraicTopology.quasiIso_relativeSingularChainMap_of_quasiIso`: a map of pairs that is a
  quasi-isomorphism on both spaces is one on relative chains (five lemma along the short exact
  sequence of the pair).
-/

@[expose] public section

open CategoryTheory Limits

namespace AlgebraicTopology

variable (C : Type*) [Category* C] [Abelian C] [HasCoproducts.{0} C] (R : C)

/-- **Homotopy invariance of singular chains.** A homotopy equivalence `X ≃ₕ Y` induces a
quasi-isomorphism of singular chain complexes, with coefficients in any object `R` of an abelian
category with coproducts. -/
theorem quasiIso_singularChainMap_of_homotopyEquiv {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (H : ContinuousMap.HomotopyEquiv X Y) :
    QuasiIso (((singularChainComplexFunctor C).obj R).map (TopCat.ofHom H.toFun)) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (singularHomologyMapIso C n (TopCat.ofHom H.toFun) (TopCat.ofHom H.invFun)
    H.left_inv.some H.right_inv.some R).isIso_hom

/-- A morphism of topological pairs inducing quasi-isomorphisms of singular chains on both spaces
induces a quasi-isomorphism of relative singular chains. -/
theorem quasiIso_relativeSingularChainMap_of_quasiIso {P Q : TopPair.{0}} (f : P ⟶ Q)
    (h₁ : QuasiIso (((singularChainComplexFunctor C).obj R).map (TopPair.Hom.snd f)))
    (h₂ : QuasiIso (((singularChainComplexFunctor C).obj R).map (TopPair.Hom.fst f))) :
    QuasiIso ((relativeSingularChainFunctor C R).map f) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃
    ((singularPairShortComplexFunctor C R).map f)
    (singularPairShortComplex_shortExact _ _ _) (singularPairShortComplex_shortExact _ _ _) h₁ h₂

end AlgebraicTopology
