# K-projective replacements of unbounded module complexes

The existence problem concerns an arbitrary integer-graded cochain complex $X$ of left
modules over a ring $R$, without a commutativity assumption. The required replacement
is a quasi-isomorphism $P\to X$ with $P$ K-projective. For right modules the ring to use
is the opposite ring. The problem is to construct the whole complex and map, not just a
projective resolution of each $X^n$.

## Expansion

1. Construct the augmentation and prove that it induces an isomorphism on cohomology
   in every degree. Treat unbounded inputs, not just shifts of bounded-above complexes.
2. Separately, for every acyclic complex $A$, show that every map $P\to A$ is nullhomotopic.
   For the full Hom test, reindex the first input as a chain complex and account for the
   differential sign. Compare vanishing of cohomology of the product Hom complex in all
   degrees with vanishing of homotopy classes into all shifts of $A$.
3. To isolate the role of the bound, exhibit an acyclic complex of free modules whose
   identity has no contracting homotopy. Test the identity against the K-projective
   condition. For a proposed extension to another abelian category, identify and verify
   the existence hypotheses used by its construction separately.

## Depends on

- [Modules, specialized to rings](../../../../Algebra/modules/module.md)
- [Cochain complexes](../../complexes-and-homology/cochain-complex.md)
- [Quasi-isomorphisms](../../complexes-and-homology/homology-sequences-and-functoriality/quasi-isomorphisms-of-complexes/statement.md)
- [The K-projective condition](../homotopy-category-of-complexes/homotopically-projective-complexes/the-k-projective-condition.md)

## Proof depends on

- [Acyclic objects in the homotopy category](../homotopy-category-of-complexes/acyclic-objects-in-the-homotopy-category/the-acyclic-subcategory-by-homology.md)
- [Homotopy equivalence](../homotopy-category-of-complexes/chain-homotopy-equivalence.md)
- [The full Hom cochain complex](../../complexes-and-homology/hom-complexes-and-coefficients/hom-cochains-from-a-chain-complex/hom-cochain-complex.md)
- [Sign comparison after reindexing](../../complexes-and-homology/hom-complexes-and-coefficients/hom-cochains-from-a-chain-complex/hom-cochain-complex-iso.md)
- [Hom cohomology and shifted maps](hom-complexes-and-their-cohomology/homology-shifted-hom-equiv.md)

## Sources

- For the nullhomotopy test: the mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`CochainComplex.IsKProjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomotopyCategory/KProjective.lean#L41).
- Further reading: Nicolas Spaltenstein, [*Resolutions of unbounded complexes*](https://www.numdam.org/item/CM_1988__65_2_121_0/), Compositio Mathematica, 1988 (not read; unverified).
