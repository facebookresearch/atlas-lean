/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Topology.Sets.Compacts
public import MathlibExt.Algebra.Homology.LinearHomCochainComplex
public import MathlibExt.AlgebraicTopology.SingularHomology.Integral
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomology
public import MathlibExt.Algebra.Homology.ExactColimits
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# Compact supports in singular cohomology

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.3,
  pp. 243–244, cohomology with compact supports. Page numbers here are those of that edition.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex

universe u

namespace AlgebraicTopology.CompactSupport

variable (X : TopCat.{u}) (G : AddCommGrpCat.{u})

local notation "dual" => linearHomCochainComplexFunctor ℤ AddCommGrpCat G ⋙
  Functor.mapHomologicalComplex (forget₂ (ModuleCat ℤ) AddCommGrpCat) (ComplexShape.up ℕ)

/-- **Pairs indexed by compact subsets.** For a space $X$ and compact subsets $K\subseteq L$,
the identity on $X$ and the inclusion $X\setminus L\hookrightarrow X\setminus K$ give a map
of pairs $(X,X\setminus L)\to(X,X\setminus K)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, pp. 243–244, compact complement pairs. -/
def complementPairs : Compacts X ⥤ TopPair.{u}ᵒᵖ where
  obj K := op (TopPair.ofSubset (X := X) (K : Set X)ᶜ)
  map {K L} f := (TopPair.ofHom (X := TopPair.ofSubset (X := X) (L : Set X)ᶜ)
    (Y := TopPair.ofSubset (X := X) (K : Set X)ᶜ) (𝟙 X)
    (TopCat.ofHom (ContinuousMap.inclusion (Set.compl_subset_compl.mpr (leOfHom f)))) rfl).op
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **Relative cochains at compact subsets.** For a space $X$ and abelian group $G$, each compact
$K\subseteq X$ gives the singular cochain complex of $(X,X\setminus K)$ with coefficients in
$G$. Enlarging $K$ acts by pullback along the inclusion of complement pairs.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, pp. 243–244. -/
def stages : Compacts X ⥤ CochainComplex AddCommGrpCat.{u} ℕ :=
  complementPairs X ⋙
    (relativeSingularChainFunctor.{u} AddCommGrpCat.{u} singularIntegralCoefficients.{u}).op ⋙ dual

/-- **Compactly supported singular cochain complex.** For a space $X$ and an abelian group $G$,
take the direct limit of the relative singular cochain complexes of $(X,X\setminus K)$ over
compact subsets $K$ ordered by inclusion.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, pp. 243–244, for the directed union of the relative cochain groups. -/
def cochains : CochainComplex AddCommGrpCat.{u} ℕ := colimit (stages X G)

set_option backward.isDefEq.respectTransparency false in
private def ambientCocone : Cocone (stages X G) where
  pt := (dual).obj (op (singularIntegralChainFunctor.obj X))
  ι.app K := (dual).map (relativeSingularChainQuotient AddCommGrpCat.{u}
    singularIntegralCoefficients.{u} ((complementPairs X).obj K).unop).op
  ι.naturality K L f := by
    let g := ((complementPairs X).map f).unop
    let F := relativeSingularChainFunctor.{u} AddCommGrpCat.{u} singularIntegralCoefficients.{u}
    change (dual).map (F.map g).op ≫ (dual).map _ = (dual).map _ ≫ 𝟙 _
    rw [Category.comp_id, ← Functor.map_comp, ← op_comp, relativeSingularChainQuotient_naturality]
    change (dual).map (((singularIntegralChainFunctor.map (𝟙 X)) ≫ _).op) = _
    rw [singularIntegralChainFunctor.map_id X, Category.id_comp]

/-- **Forgetting the compact support of a cochain.** For a space $X$ and an abelian group $G$,
map the direct limit of relative singular cochains over compact $K\subseteq X$ to ordinary
singular cochains. At the $K$ stage this precomposes each cochain with the chain quotient
from $X$ to $(X,X\setminus K)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 243, for the inclusion of cochains with compact support. -/
@[no_expose] def inclusion : cochains X G ⟶ (dual).obj (op (singularIntegralChainFunctor.obj X)) :=
  colimit.desc _ (ambientCocone X G)

private lemma stage_inclusion (K : Compacts X) (n : ℕ) (a : ((stages X G).obj K).X n) :
    (inclusion X G).f n ((colimit.ι (stages X G) K).f n a) =
      (relativeSingularChainQuotient AddCommGrpCat.{u} singularIntegralCoefficients.{u}
        ((complementPairs X).obj K).unop).f n ≫ a :=
  ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (colimit.ι_desc (ambientCocone X G) K) n) a

private lemma exists_stage (n : ℕ) (a : (cochains X G).X n) :
    ∃ (K : Compacts X) (b : ((stages X G).obj K).X n), (colimit.ι (stages X G) K).f n b = a :=
  Concrete.isColimit_exists_rep _ (isColimitOfPreserves (eval AddCommGrpCat.{u} (.up ℕ) n)
    (colimit.isColimit (stages X G))) a

private abbrev seqAt (K : Compacts X) (n : ℕ) :=
  ((singularPairShortComplexFunctor AddCommGrpCat.{u} singularIntegralCoefficients.{u}).obj
    ((complementPairs X).obj K).unop).map (eval AddCommGrpCat.{u} (.down ℕ) n)

private lemma shortExactAt (K : Compacts X) (n : ℕ) : (seqAt X K n).ShortExact :=
  (singularPairShortComplex_shortExact AddCommGrpCat.{u}
    singularIntegralCoefficients.{u} _).map_of_exact _


lemma inclusion_injective (n : ℕ) : Function.Injective ((inclusion X G).f n) := by
  apply (((inclusion X G).f n).hom.ker_eq_bot_iff).mp
  apply le_antisymm _ bot_le
  intro a ha
  obtain ⟨K, b, rfl⟩ := exists_stage X G n a
  change (inclusion X G).f n ((colimit.ι (stages X G) K).f n b) = 0 at ha
  rw [stage_inclusion] at ha
  have : Epi (seqAt X K n).g := (shortExactAt X K n).epi_g
  change (seqAt X K n).X₃ ⟶ G at b
  have hb : b = 0 := (cancel_epi (seqAt X K n).g).mp (ha.trans comp_zero.symm)
  subst b
  exact map_zero ((colimit.ι (stages X G) K).f n).hom

/-- **Which ordinary cochains have compact support.** A singular $n$-cochain on a space $X$
with values in an abelian group $G$ lies in the image of compactly supported cochains exactly
when its restriction to $X\setminus K$ is zero for some compact $K\subseteq X$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 243, definition of singular cochains with compact support. -/
theorem mem_range_inclusion_iff (n : ℕ) (a : (singularIntegralChainFunctor.obj X).X n ⟶ G) :
    a ∈ ((inclusion X G).f n).hom.range ↔ ∃ K : Compacts X,
      (singularIntegralChainFunctor.map (TopPair.ofSubset (X := X) (K : Set X)ᶜ).map).f n ≫
        a = 0 := by
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨K, b, rfl⟩ := exists_stage X G n c
    refine ⟨K, ?_⟩
    change (seqAt X K n).f ≫ (inclusion X G).f n ((colimit.ι (stages X G) K).f n b) = 0
    rw [stage_inclusion]
    change (seqAt X K n).X₃ ⟶ G at b
    change (seqAt X K n).f ≫ (seqAt X K n).g ≫ b = 0
    rw [← Category.assoc, (seqAt X K n).zero, zero_comp]
  · rintro ⟨K, h⟩
    have hs := shortExactAt X K n
    have : Epi (seqAt X K n).g := hs.epi_g
    refine ⟨(colimit.ι (stages X G) K).f n (hs.exact.desc a h), ?_⟩
    exact (stage_inclusion X G K n _).trans (hs.exact.g_desc a h)

/-- **Compactly supported singular cohomology.** For a space $X$, an abelian group $G$ and
$n\ge 0$, take degree-$n$ cohomology of the singular cochain complex with compact supports.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 243. -/
def cohomology (n : ℕ) : AddCommGrpCat.{u} := (cochains X G).homology n

/-- **Direct-limit formula for compactly supported singular cohomology.** For any space $X$,
abelian group $G$ and $n\ge 0$, there is a canonical isomorphism
$H_c^n(X;G)\cong\varinjlim_K H^n(X,X\setminus K;G)$. The index consists of the compact
subsets of $X$ ordered by inclusion. For $K\subseteq L$, the transition map is induced by
the inclusion of pairs $(X,X\setminus L)\to(X,X\setminus K)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 244, following Proposition 3.33. -/
def cohomologyColimitIso (n : ℕ) : cohomology X G n ≅
    colimit (stages X G ⋙ homologyFunctor AddCommGrpCat.{u} (.up ℕ) n) :=
  homologyColimitIso (stages X G) n

@[reassoc]
lemma fromStage_comp_cohomologyColimitIso (n : ℕ) (K : Compacts X) :
    homologyMap (colimit.ι (stages X G) K) n ≫ (cohomologyColimitIso X G n).hom =
      colimit.ι (stages X G ⋙ homologyFunctor AddCommGrpCat.{u} (.up ℕ) n) K :=
  map_ι_comp_homologyColimitIso_hom (stages X G) n K

/-- **Compact spaces require no support restriction.** If $X$ is compact, the inclusion of
compactly supported singular cochains on $X$ into all singular cochains, with coefficients
in any abelian group $G$, is an isomorphism of cochain complexes.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 244, compact case following Proposition 3.33. -/
theorem isIso_inclusion_of_compactSpace [CompactSpace X] : IsIso (inclusion X G) := by
  have (n : ℕ) : IsIso ((inclusion X G).f n) := by
    have : Mono ((inclusion X G).f n) := (AddCommGrpCat.mono_iff_injective _).mpr
      (inclusion_injective X G n)
    have : Epi ((inclusion X G).f n) := by
      apply (AddCommGrpCat.epi_iff_surjective _).mpr
      intro a
      apply (mem_range_inclusion_iff X G n a).mpr
      let K : Compacts X := ⊤
      let P := TopPair.ofSubset (X := X) (K : Set X)ᶜ
      refine ⟨K, ?_⟩
      have : IsEmpty P.snd := ⟨fun x => x.2 (Set.mem_univ _)⟩
      have hz := isZero_singularChainFunctor_of_isEmpty AddCommGrpCat.{u}
        singularIntegralCoefficients.{u} P.snd
      exact ((eval AddCommGrpCat.{u} (.down ℕ) n).map_isZero hz).eq_of_src ..
    exact isIso_of_mono_of_epi _
  exact Hom.isIso_of_components _

/-- **Compactly supported cohomology of a compact space.** For a compact space $X$, any
abelian coefficient group $G$ and $n\ge 0$, forgetting supports induces an isomorphism
$H_c^n(X;G)\cong H^n(X;G)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 244, compact case following Proposition 3.33. -/
def cohomologyIsoOfCompactSpace [CompactSpace X] (n : ℕ) : cohomology X G n ≅
    ((dual).obj (op (singularIntegralChainFunctor.obj X))).homology n := by
  have := isIso_inclusion_of_compactSpace X G
  exact homologyMapIso (asIso (inclusion X G)) n

end AlgebraicTopology.CompactSupport
