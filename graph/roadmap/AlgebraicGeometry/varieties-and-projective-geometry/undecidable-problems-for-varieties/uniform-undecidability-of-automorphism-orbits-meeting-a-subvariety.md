# A fixed variety and point for which automorphism orbits meeting nice subvarieties are undecidable

There are a fixed nice variety over $\mathbb{Q}$ and a fixed rational point on it for which no algorithm decides which nice subvarieties meet the orbit of the point under the automorphism group.

**Setting (Poonen).** A *variety* over a field $k$ is a separated scheme of finite type over $k$, and it is *nice* if it is smooth, projective and geometrically integral. So that inputs are finite objects, a complex variety is given by equations whose coefficients lie in a finitely generated subfield $K \subseteq \mathbb{C}$, itself given as the fraction field of $\mathbb{Z}[x_1, \dots, x_n]/(f_1, \dots, f_m)$ for explicit $f_i \in \mathbb{Z}[x_1, \dots, x_n]$ generating a prime ideal, with elements of $K$ written as rational expressions in the generators. $\operatorname{Aut} X$ is the group of automorphisms of $X$ as a variety.

**Theorem (Poonen).** There are a fixed nice $\mathbb{Q}$-variety $X$ and a fixed rational point $x \in X(\mathbb{Q})$ such that no algorithm decides, given a nice $\mathbb{Q}$-subvariety $Z \subseteq X$, whether $Z$ meets the orbit $\{\sigma x : \sigma \in \operatorname{Aut} X\}$ (Theorem 1.2 of arXiv:0902.3571v1); for this $X$, $\operatorname{Aut} X = \operatorname{Aut} X_{\mathbb{C}}$, so it does not matter whether automorphisms defined over $\mathbb{Q}$ or over $\mathbb{C}$ are allowed.

## Depends on

- [Geometrically reduced variety over a field](../../schemes-and-morphisms/varieties-over-a-field/is-variety.md)
- [Smooth morphisms of schemes](../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
- [Projectivity over a field](../../not-yet-classified/projective-space/is-projective.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [Whether an automorphism of a variety maps a point into a subvariety is undecidable](automorphism-mapping-a-point-into-a-nice-subvariety-is-undecidable.md)
- [A smooth hypersurface with the same integer solvability](smooth-hypersurface-with-the-same-integer-solvability.md)
- [Re-embedding an affine scheme so that its projective closure is smooth](reembedding-an-affine-scheme-with-smooth-projective-closure.md)

## Proof depends on

- [Lagrange's four-square theorem](../../../NumberTheory/quadratic-forms-sums-of-squares/sums-of-squares/lagrange-four-square-theorem.md)

## Expansion

In the proof of [the non-uniform version](automorphism-mapping-a-point-into-a-nice-subvariety-is-undecidable.md), $X$ and $x$ depend only on $n$. Solvability is already undecidable for polynomials of fixed degree in a fixed number of variables, over the natural numbers (Matiyasevich) and, after Lagrange's four-square theorem, over the integers; the smooth hypersurfaces with the same integer solvability then form an algebraic family whose resolutions of singularities have bounded complexity, so the re-embedding lands in a projective space of bounded dimension, embedded in one of fixed dimension $D$, and one takes $n = D + 1$. A complete expansion links pages for the uniform undecidability of Hilbert's tenth problem in fixed degree and number of variables, and for the bounded-complexity resolution and bounded embedding dimension across the hypersurface family. The family assertion is used in §5 without a separate proof there.

## Sources

- B. Poonen, "Automorphisms mapping a point into a subvariety", *Journal of Algebraic Geometry* 20(4):785–794, 2011, doi:[10.1090/S1056-3911-2011-00543-2](https://doi.org/10.1090/S1056-3911-2011-00543-2); read as arXiv:0902.3571v1 ([arXiv](https://arxiv.org/abs/0902.3571v1)), whose numbering is used: Theorem 1.2 with the conventions of Section 1, and Section 5.
