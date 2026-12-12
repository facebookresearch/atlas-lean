/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.Kification
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import MathlibExt.Topology.Category.TopCat.ZerothHomotopy

/-!
# The singular simplicial set and chain complex of a compactly generated replacement

## References

* J. F. Davis and P. Kirk,
  [*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
  §6.1.1(4), p. 113.
-/

public noncomputable section

universe p u v w

open CategoryTheory AlgebraicTopology Limits Topology

namespace CompactlyGenerated.Kification

-- Forget the extra compact-generation structure after applying the existing right adjoint.
abbrev replacement := TopCat.toCompactlyGenerated.{p,u} ⋙ compactlyGeneratedToTop

abbrev comparison : replacement.{p,u} ⟶ 𝟭 TopCat.{u} :=
  GeneratedByTopCat.adjCounit (X := compactHausProbes.{p})

/-- **Compact generation induces an isomorphism of singular simplicial sets.**
Postcomposition with the comparison to the original space is an isomorphism of singular
simplicial sets. In particular it identifies individual simplices compatibly with every
face and degeneracy, not just with the alternating boundary.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
§6.1.1(4), p. 113, for singular chains of Hausdorff spaces. The simplicial statement
without separation assumptions is derived here. -/
theorem isIso_singular_comparison (X : TopCat.{u}) :
    IsIso (TopCat.toSSet.map (comparison.{p}.app X)) := by
  rw [NatTrans.isIso_iff_isIso_app]; intro n; rw [isIso_iff_bijective]
  let K : TopCat.{u} := TopCat.of (Space.{p} X)
  let e := K.toSSetObjEquiv n
  let d := X.toSSetObjEquiv n
  have point (a) (t) : d ((TopCat.toSSet.map (comparison.{p}.app X)).app n a) t =
      compare.{p} X (e a t) := rfl
  constructor
  · intro a b h; apply e.injective; apply ContinuousMap.ext; intro t
    exact (points.{p} X).injective ((point a t).symm.trans
      ((congrArg (fun z => d z t) h).trans (point b t)))
  · intro a
    have : FirstCountableTopology (Convexity.StdSimplex ℝ (Fin (n.unop.len + 1))) :=
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).firstCountableTopology
    let l : C(Convexity.StdSimplex ℝ (Fin (n.unop.len + 1)), K) :=
      liftProbe.{p} (X := (X : Type u)) (d a)
    refine ⟨e.symm l, d.injective (ContinuousMap.ext (fun t => ?_))⟩
    refine (point (e.symm l) t).trans ?_
    exact (congrArg (fun k : C(_, K) => compare.{p} X (k t)) (e.apply_symm_apply l)).trans
      (compare_liftProbe.{p} (X := (X : Type u)) (d a) t)

/-- **The singular simplicial comparison is natural in the original space.**
The singular simplicial set functors before and after compact generation are naturally
isomorphic, with the comparison induced by the pointwise identity on each space.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
§6.1.1(4), p. 113. Naturality at simplicial level and arbitrary targets are derived here. -/
def singularIso : replacement.{p,u} ⋙ TopCat.toSSet ≅ TopCat.toSSet :=
  NatIso.ofComponents (fun X => by
    have := isIso_singular_comparison.{p} X; exact asIso (TopCat.toSSet.map (comparison.app X)))
    (fun f => by simp only [asIso_hom, Functor.comp_map, ← TopCat.toSSet.map_comp];
                 exact congrArg _ (comparison.naturality f))

@[simp] lemma singularIso_hom_app (X : TopCat.{u}) :
    singularIso.{p}.hom.app X = TopCat.toSSet.map (comparison.app X) := by rfl

/-- **Compact generation induces a bijection on unbased path components.**
The map on path components induced by the projection from the compactly generated replacement
is a bijection of sets, also for an empty or disconnected space. No assertion about the
quotient topologies on the two component sets is needed.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
§6.1.1(3)–(5), pp. 112–113, for compactly generated probes and the singular and homotopy
invariants of Hausdorff spaces. The unbased component comparison is derived here. -/
theorem bijective_componentMap (X : TopCat.{u}) :
    Function.Bijective (TopCat.zerothHomotopyMap (comparison.{p}.app X)) := by
  let e := (SSet.π₀Functor.mapIso (singularIso.{p}.app X)).toEquiv
  let d := (TopCat.zerothHomotopyEquiv (X := replacement.{p}.obj X)).trans
    (e.trans (TopCat.zerothHomotopyEquiv (X := X)).symm)
  have h (a) : d a = TopCat.zerothHomotopyMap (comparison.{p}.app X) a := by
    apply TopCat.zerothHomotopyEquiv.injective
    exact (TopCat.zerothHomotopyEquiv.apply_symm_apply _).trans
      (TopCat.zerothHomotopyEquiv_naturality _ _).symm
  exact (funext h) ▸ d.bijective

variable (C : Type u) [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] (R : C)

/-- **The singular chain comparison for compact generation is a natural chain isomorphism.**
With any fixed coefficient object in a preadditive category admitting the required
coproducts, the comparison between singular chains of the compactly generated replacement
and the original space is a natural isomorphism of chain complexes.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
§6.1.1(4), p. 113, for ordinary singular chains of Hausdorff spaces. The coefficient
and functorial versions without separation are derived here. -/
def singularChainsIso : replacement.{p,w} ⋙ (singularChainComplexFunctor C).obj R ≅
    (singularChainComplexFunctor C).obj R :=
  Functor.isoWhiskerRight singularIso.{p} ((SSet.chainComplexFunctor C).obj R)

/-- **Compact generation preserves singular homology by the actual induced map.**
In every nonnegative degree, the canonical projection induces a natural isomorphism on
singular homology with the indicated coefficients whenever the coefficient category has
homology.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf),
§6.1.1(4), p. 113, for the chain-level identification. The homology comparison is derived here. -/
def singularHomologyIso [CategoryWithHomology C] (n : ℕ) :
    replacement.{p,w} ⋙ (singularHomologyFunctor C n).obj R ≅ (singularHomologyFunctor C n).obj R :=
  Functor.isoWhiskerRight (singularChainsIso.{p} C R) (HomologicalComplex.homologyFunctor _ _ n)

@[simp] lemma singularChainsIso_hom_app (X : TopCat.{w}) : (singularChainsIso.{p} C R).hom.app X =
    ((singularChainComplexFunctor C).obj R).map (comparison.app X) := by rfl

@[simp] lemma singularHomologyIso_hom_app [CategoryWithHomology C] (n : ℕ) (X : TopCat.{w}) :
    (singularHomologyIso.{p} C R n).hom.app X =
      ((singularHomologyFunctor C n).obj R).map (comparison.app X) := by rfl

end CompactlyGenerated.Kification
