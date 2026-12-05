# Pushout between undercategories preserves compact objects

Let $C$ be a compactly generated $\mathcal U$-presentable infinity-category and let $x	o y$ be a morphism. Pushout defines $C_{x/}→C_{y/}$. It sends compact objects of $C_{x/}$ to compact objects of $C_{y/}$. Compactness is relative to U-small filtered diagrams in the indicated undercategory.

## Proof sketch

The right adjoint composes y→z with x→y. Filtered indexing categories are weakly contractible, so the undercategory projections create their colimits: coherent maps from the fixed source assemble to the same source because the colimit of its constant filtered diagram is itself. The right adjoint therefore preserves filtered colimits. The mapping-space adjunction proves compact preservation with respect to small filtered diagrams.

## Depends on

- [Presentable infinity-categories](../../presentable-infinity-category.md)
- [Kappa-compact object in an infinity-category](../../kappa-compact-object.md)
- [Adjunction of infinity-categories](../../../../../higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/infinity-adjunction.md)

## Proof depends on

- [Compact preservation and continuity of the right adjoint](../../../localizations-and-adjoints/compact-preservation-adjoint-continuity.md)

## Sources

- Akhil Mathew, The Galois group of a stable homotopy theory, Advances in Mathematics 291 (2016), 403–541, DOI 10.1016/j.aim.2015.12.017 — [source edition](https://arxiv.org/pdf/1404.2156v2), §6.4, paragraph after Lemma 6.22: pushout $C_{x/}→C_{y/}$ preserves compact objects because its right adjoint commutes with filtered colimits.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 4.4.2.9, weakly contractible colimits through the undercategory left fibration.
