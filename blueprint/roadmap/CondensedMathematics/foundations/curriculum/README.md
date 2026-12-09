# Condensed mathematics: a graduate reading guide

This guide orders a graduate elective on condensed sets and condensed abelian groups, following
Scholze's *Lectures on Condensed Mathematics*. It links the Mathlib declarations that state each
notion, and the existing Topology development on solid condensed homology. It is an exposition:
it states no result of its own and counts toward no total.

## Before you start

- The [sites and sheaves guide](../../../CategoryTheory/sites-and-sheaves/curriculum/README.md), steps 1–7,
  especially the coherent topology and dense subsites.
- Compact Hausdorff spaces, profinite sets and Stone duality
  ([general topology](../../../Topology/general-topology/README.md)).
- [Abelian categories](../../../CategoryTheory/additive-and-abelian-categories/README.md) and the
  [homological algebra guide](../../../CategoryTheory/homological-algebra/curriculum/README.md), steps 1–4.

## Hypotheses and conventions

- **Size.** Sheaves on the category of *all* profinite sets do not form a category in a fixed
  universe. Scholze defines condensed sets as a filtered colimit over cutoff cardinals of
  `κ`-condensed sets (Definition 2.11). The linked declaration [Condensed](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Basic.lean#L42 "Condensed") is the category of
  sheaves, for the coherent topology on compact Hausdorff spaces of one universe, with values in
  a given category. [CondensedSet](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Basic.lean#L49 "CondensedSet") takes values in sets of the next universe. Statements that
  compare the two definitions need care with universe levels.
- **Light condensed sets.** Sheaves on *light* profinite sets, the countable limits of finite
  sets
  ([LightCondensed](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Light/Basic.lean#L27 "LightCondensed"), [LightCondSet](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Light/Basic.lean#L34 "LightCondSet"), over [LightProfinite](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/LightProfinite/Basic.lean#L42 "LightProfinite")), avoid the cutoff and form a
  category in a fixed universe. The 2019 lectures cited below do not treat them, and results
  proved for one variant do not automatically hold for the other.
- **Test categories.** Compact Hausdorff spaces, profinite sets and extremally disconnected
  (Stonean) spaces give equivalent sheaf categories ([Condensed.ProfiniteCompHaus.equivalence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Equivalence.lean#L93 "Condensed.ProfiniteCompHaus.equivalence"),
  [Condensed.StoneanCompHaus.equivalence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Equivalence.lean#L50 "Condensed.StoneanCompHaus.equivalence")). This is the comparison lemma of the sites guide.
- **Separation.** Scholze Theorem 2.16 compares condensed sets with spaces.
  - Compact Hausdorff spaces are equivalent to quasicompact quasiseparated condensed sets (part
    (i)).
  - Compactly generated weak Hausdorff spaces embed fully faithfully into quasiseparated condensed
    sets (part (ii) and the appendix to Lecture II). This is an embedding, not an equivalence.

## Reading order

1. **The test categories.** See [CompHaus](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/CompHaus/Basic.lean#L43 "CompHaus"), [Profinite](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/Profinite/Basic.lean#L49 "Profinite"), [Stonean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/Stonean/Basic.lean#L50 "Stonean") and [LightProfinite](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/LightProfinite/Basic.lean#L42 "LightProfinite"),
   with Scholze §1 (Definition 1.2, the pro-étale site of a point) and Definition 2.4 (Gleason's
   extremally disconnected spaces).
2. **Condensed objects.** See [Condensed](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Basic.lean#L42 "Condensed") and [CondensedSet](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Basic.lean#L49 "CondensedSet"). The explicit sheaf condition
   (finite coproducts and an equalizer condition) is [Condensed.equalizerCondition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Explicit.lean#L132 "Condensed.equalizerCondition").
3. **Comparison with topological spaces.** Topological spaces map to condensed sets
   ([TopCat.toCondensedSet](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/TopComparison.lean#L137 "TopCat.toCondensedSet")), with left adjoint [condensedSetToTopCat](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/TopCatAdjunction.lean#L81 "condensedSetToTopCat")
   ([CondensedSet.topCatAdjunction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/TopCatAdjunction.lean#L131 "CondensedSet.topCatAdjunction")). Read Scholze Theorem 2.16 and the appendix to Lecture II.
4. **Discrete objects.** The constant-sheaf functor ([Condensed.discrete](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Discrete/Basic.lean#L44 "Condensed.discrete")) is left adjoint to
   the underlying object functor ([Condensed.discreteUnderlyingAdj](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Discrete/Basic.lean#L58 "Condensed.discreteUnderlyingAdj")). The light version is
   [LightCondensed.discrete](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Discrete/Basic.lean#L72 "LightCondensed.discrete").
5. **Condensed abelian groups and modules.** The linked definitions are [CondensedAb](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Module.lean#L61 "CondensedAb") and
   [CondensedMod](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Module.lean#L40 "CondensedMod"). For Scholze's condensed abelian groups (Definition 2.11) and `κ`-condensed
   abelian groups, Theorems 1.10 and 2.2 give an abelian category satisfying Grothendieck's axioms
   AB3, AB4, AB5, AB6, AB3* and AB4*. These theorems are textbook reading about Scholze's
   definitions and are not attributed to the linked declarations.
6. **Solid abelian groups.** For a profinite `S = lim Sᵢ`, `ℤ[S]^■ = lim ℤ[Sᵢ]`, and solid abelian
   groups are defined from these (Scholze Definition 5.1). The linked predicate
   [CondensedMod.IsSolid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Condensed/Solid.lean#L82 "CondensedMod.IsSolid") agrees with this notion for `R = ℤ`. For general rings `R` it is not
   the notion of solid `R`-module. Continue with the existing light-condensed development:
   [solid light condensed abelian groups](../../../Topology/algebraic-topology/homology-cohomology/solid-condensed-homology-of-cw-complexes/is-solid.md),
   [the solidification adjunction](../../../Topology/algebraic-topology/homology-cohomology/solid-condensed-homology-of-cw-complexes/solidification-adjunction.md),
   [the derived category of light condensed abelian groups](../../../Topology/algebraic-topology/homology-cohomology/solid-condensed-homology-of-cw-complexes/dlight-cond-ab.md)
   and the rest of
   [solid condensed homology of CW complexes](../../../Topology/algebraic-topology/homology-cohomology/solid-condensed-homology-of-cw-complexes/README.md).
7. **Analytic rings.** Scholze Lectures VII–VIII (Definitions 7.1 and 7.4, Theorem 8.1) are the
   horizon of this guide and are reading only.

## Examples and exercises

- Show that a condensed set's value on the point is a set, and compute it for
  `TopCat.toCondensedSet X`.
- Show that for a compact Hausdorff space `S`, the represented condensed set is the condensed set
  of the space `S`.
- Show that `ℝ` with its usual topology and `ℝ` with the discrete topology give different
  condensed abelian groups, and that the identity map induces a map between them that is not an
  isomorphism.
- Show that the map `ℝ_disc → ℝ` of condensed abelian groups is a monomorphism with nonzero
  cokernel, and that the cokernel's value on the point is zero. Evaluation at the point is exact,
  since the point is extremally disconnected, but it does not detect nonzero objects.
- Using the explicit sheaf condition, show that a presheaf on extremally disconnected sets is a
  sheaf exactly when it sends finite disjoint unions to products.

## Scope

- **Owned elsewhere.** Solid homology, singular chains of light condensed abelian groups and the
  CW comparison belong to the existing Topology development linked in step 6.
- **Not covered.** Discrete adic spaces and globalization (Scholze Lecture IX, Definition 9.5)
  are pointers only. Liquid vector spaces are also outside this guide.
- **Not covered.** Pyknotic sets, which differ in their universe conventions.

## Sources

- P. Scholze, *Lectures on Condensed Mathematics*, lecture notes with D. Clausen (2019), Lectures
  I, II (and appendix), V and VII–IX: Definitions 1.2, 2.1, 2.4, 2.11, 5.1, 7.1, 7.4, 9.5;
  Theorems 1.10, 2.2, 2.16, 8.1.
