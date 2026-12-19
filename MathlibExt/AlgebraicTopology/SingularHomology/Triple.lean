/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerData
public import MathlibExt.AlgebraicTopology.SingularHomology.Integral
public import MathlibExt.AlgebraicTopology.EilenbergSteenrod.TripleSequence
public import MathlibExt.Topology.Category.TopCat.Subspace
public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplex

/-!
# The quotient-chain sequence and the singular homology boundary of a triple

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.1,
  pp. 118–119, the long exact sequence of a triple following Proposition 2.19.
  Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace AlgebraicTopology.SingularTriple

universe w u v

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (G : C) (T : TopTriple.{w})

abbrev chains : ShortComplex (ChainComplex C ℕ) :=
  Abelian.SpectralObject.intervalQuotientSequence ((singularChainComplexFunctor C).obj G) T.obj

lemma chains_f :
    (chains G T).f = (relativeSingularChainFunctor C G).map (topTriplePair01To02.app T) := by
  let F := (singularChainComplexFunctor C).obj G
  let f := F.map (T.obj.map' 0 1)
  apply (cancel_epi (cokernel.π f)).mp
  dsimp only [chains, Abelian.SpectralObject.intervalQuotientSequence,
    Abelian.cokernelTriangleSequence, cokernel.map]
  erw [cokernel.π_desc]

lemma chains_g :
    (chains G T).g = (relativeSingularChainFunctor C G).map (topTriplePair02To12.app T) := by
  let F := (singularChainComplexFunctor C).obj G
  let f := F.map (T.obj.map' 0 2)
  apply (cancel_epi (cokernel.π f)).mp
  dsimp only [chains, Abelian.SpectralObject.intervalQuotientSequence,
    Abelian.cokernelTriangleSequence, cokernel.map]
  erw [cokernel.π_desc, Category.id_comp]
  have h := relativeSingularChainQuotient_naturality C G (topTriplePair02To12.app T)
  change _ = F.map (𝟙 _) ≫ _ at h
  rw [F.map_id] at h
  exact (h.trans (Category.id_comp _)).symm

/-- **Short exact sequence of singular chains of a triple.**
Let $B\hookrightarrow A\hookrightarrow X$ be embeddings of spaces and $G$ an object of an
abelian category admitting coproducts indexed by sets of singular simplices. The inclusions
of pairs give a short exact sequence of singular chain complexes
$0\to C_*(A,B;G)\to C_*(X,B;G)\to C_*(X,A;G)\to0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, pp. 118–119, for integral chains; §2.2, p. 153, notes that all of §2.1
carries over to an arbitrary coefficient group $G$ with no change in the proofs (not read;
unverified). This declaration allows embeddings and an object $G$ of any abelian category with
the required coproducts. -/
theorem chains_shortExact : (chains G T).ShortExact := by
  let F := (singularChainComplexFunctor C).obj G
  have : Mono (F.map (T.obj.map' 1 2)) :=
    ((singularPairChainMonoArrowFunctor C G).obj (topTriplePair12.obj T)).prop
  exact Abelian.cokernelTriangleSequence_shortExact _ _ _ _

abbrev chainsInt : ShortComplex (ChainComplex C ℤ) :=
  (chains G T).map (ComplexShape.embeddingDownNatToIntExtendFunctor C)

theorem chainsInt_shortExact : (chainsInt G T).ShortExact :=
  _root_.ShortComplex.ShortExact.map_embeddingDownNatToIntExtend _ (chains_shortExact G T)

/-- **Connecting homomorphism of a singular triple.** For a triple of embeddings
$B\hookrightarrow A\hookrightarrow X$ and an integer $n$, the connecting homomorphism
$H_n(X,A;G)\to H_{n-1}(A,B;G)$ is the boundary of the short exact sequence of the three
relative singular chain complexes. Here $G$ is an object of an abelian category admitting
coproducts indexed by sets of singular simplices.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, p. 118, for integral coefficients, and §2.2, p. 153, for an arbitrary
coefficient group (not read; unverified). This declaration allows an object of any abelian
category with the required coproducts. -/
def boundary (n : ℤ) : (relativeSingularHomologyIntFunctor C G n).obj (topTriplePair12.obj T) ⟶
    (relativeSingularHomologyIntFunctor C G (n - 1)).obj (topTriplePair01.obj T) :=
  (chainsInt_shortExact G T).δ n (n - 1) (by simp)

-- Quotient the two absolute terms of the pair sequence by chains in the smallest space.
private def pairToTriple : (singularPairCokernelSequenceFunctor C G).obj (topTriplePair12.obj T) ⟶
    chains G T where
  τ₁ := relativeSingularChainQuotient C G (topTriplePair01.obj T)
  τ₂ := relativeSingularChainQuotient C G (topTriplePair02.obj T)
  τ₃ := 𝟙 _
  comm₁₂ := by
    rw [chains_f]
    exact relativeSingularChainQuotient_naturality C G (topTriplePair01To02.app T)
  comm₂₃ := by
    rw [chains_g]
    let F := (singularChainComplexFunctor C).obj G
    have h := relativeSingularChainQuotient_naturality C G (topTriplePair02To12.app T)
    change _ = F.map (𝟙 _) ≫ _ at h
    rw [F.map_id] at h
    exact (h.trans (Category.id_comp _)).trans (Category.comp_id _).symm

/-- **The triple boundary is the pair boundary followed by passage to relative homology.**
Let $B\hookrightarrow A\hookrightarrow X$ be embeddings of spaces and $G$ an object of an
abelian category admitting coproducts indexed by sets of singular simplices. For every integer
$n$, the connecting map
from $H_n(X,A;G)$ to $H_{n-1}(A,B;G)$ agrees with the boundary into $H_{n-1}(A;G)$ followed
by the map induced by the quotient of the singular chains of $A$ by the chains of $B$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, pp. 115–118, for the pair and triple connecting maps. Their compatibility
for these coefficients is derived here. -/
theorem boundary_eq_pair_boundary (n : ℤ) : boundary G T n =
    (relativeSingularBoundaryIntRel C G n (n - 1) (by simp)).app (topTriplePair12.obj T) ≫
      homologyMap (relativeSingularChainIntQuotient C G (topTriplePair01.obj T)) (n - 1) := by
  let E := ComplexShape.embeddingDownNatToIntExtendFunctor C
  let φ := E.mapShortComplex.map (pairToTriple G T)
  have e := HomologySequence.δ_naturality φ
    (singularPairShortComplexIntFunctor_obj_shortExact C G (topTriplePair12.obj T))
    (chainsInt_shortExact G T) n (n - 1) (by simp)
  change _ = homologyMap (E.map (𝟙 _)) n ≫ boundary G T n at e
  rw [E.map_id, homologyMap_id] at e
  exact (e.trans (Category.id_comp (boundary G T n))).symm

lemma boundary_eq_tripleBoundaryNatTrans (n : ℤ) : boundary G T n =
    ((singularHomologyIntData C G).tripleBoundaryNatTrans n).app T := by
  rw [TopPair.HomologyTheoryData.tripleBoundaryNatTrans_app, singularHomologyIntData_boundary,
    singularHomologyIntData_toRelative]
  exact boundary_eq_pair_boundary G T n

abbrev ofSubsets {X : TopCat.{w}} {A B : Set X} (h : B ⊆ A) : TopTriple.{w} :=
  ⟨ComposableArrows.mk₂ (subspaceInclOfSubset h) (subspaceIncl A),
    (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ A)).of_comp_iff.mp
      (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ B)),
    Topology.IsEmbedding.subtypeVal⟩

private lemma exact_segment (n : ℤ) :
    let H := relativeSingularHomologyIntFunctor C G
    (ComposableArrows.mk₅ ((H n).map (topTriplePair01To02.app T))
      ((H n).map (topTriplePair02To12.app T)) (boundary G T n)
      ((H (n - 1)).map (topTriplePair01To02.app T))
      ((H (n - 1)).map (topTriplePair02To12.app T))).Exact := by
  intro H
  have e := HomologySequence.composableArrows₅_exact (chainsInt_shortExact G T) n (n - 1) (by simp)
  change (ComposableArrows.mk₅ _ _ _ _ _).Exact at e
  simp only [chainsInt, ShortComplex.map_f, ShortComplex.map_g, chains_f, chains_g] at e
  exact e

/-- **Long exact sequence of integral singular homology for a triple.** Let $X$ be a space
and $B\subseteq A\subseteq X$ subspaces. For every integer $n$ the sequence
$H_n(A,B)\to H_n(X,B)\to H_n(X,A)\to H_{n-1}(A,B)\to H_{n-1}(X,B)\to H_{n-1}(X,A)$
is exact. The first two maps in each degree are induced by inclusions of pairs, and the
boundary is the connecting homomorphism of the short exact sequence of relative singular
chain complexes. All groups have integral coefficients.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, pp. 118–119, the sequence of a triple after Proposition 2.19. -/
theorem exact_integral {X : TopCat.{w}} {A B : Set X} (h : B ⊆ A) (n : ℤ) :
    let T := ofSubsets h
    let Z := singularIntegralCoefficients.{w}
    let H := relativeSingularHomologyIntFunctor AddCommGrpCat.{w} Z
    (ComposableArrows.mk₅ ((H n).map (topTriplePair01To02.app T))
      ((H n).map (topTriplePair02To12.app T)) (boundary Z T n)
      ((H (n - 1)).map (topTriplePair01To02.app T))
      ((H (n - 1)).map (topTriplePair02To12.app T))).Exact :=
  exact_segment singularIntegralCoefficients (ofSubsets h) n

end AlgebraicTopology.SingularTriple
