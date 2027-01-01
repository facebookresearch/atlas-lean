# No loops or double edges in the supersingular 2-isogeny graph when p is 1 mod 840

If $p\equiv 1\pmod{840}$, no supersingular elliptic curve in characteristic $p$ has an endomorphism of degree $2$, and two different subgroups of order $2$ of such a curve never have isomorphic quotients. So the supersingular $2$-isogeny graph has no loops and no multiple edges.

Let $p$ be a prime with $p\equiv 1\pmod{840}$, where $840=2^3\cdot3\cdot5\cdot7$, and let $E$ be a [supersingular](../../elliptic-curves-over-finite-fields/supersingular-elliptic-curves/is-supersingular.md) elliptic curve over an algebraic closure $\bar{\mathbb{F}}_p$ of $\mathbb{F}_p$. Then:

1. $E$ has no endomorphism of degree $2$; equivalently, $E/H\not\cong E$ for every subgroup $H$ of order $2$;
2. if $H\ne H'$ are subgroups of order $2$ of $E(\bar{\mathbb{F}}_p)$, then $E/H\not\cong E/H'$.

Since $p\equiv 1\pmod{12}$, every supersingular curve also has automorphism group $\{\pm1\}$, so the [supersingular $2$-isogeny graph](../../../../ComputerScience/cryptography/public-key/isogeny-and-lattice-foundations/supersingular-isogenies-and-quaternion-orders/supersingular-isogeny-graph.md), whose edges from a curve are its three subgroups of order $2$ (kernels, not neighbouring $j$-invariants), is undirected, $3$-regular and simple.

## Depends on

- [Supersingular elliptic curves](../../elliptic-curves-over-finite-fields/supersingular-elliptic-curves/is-supersingular.md)
- [Isogenies of elliptic curves and their degrees](../isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md)
- [Automorphism groups of elliptic curves](../endomorphism-rings-and-complex-multiplication/automorphism-group-of-an-elliptic-curve.md)
- [Every finite subgroup is the kernel of a separable isogeny](../isogenies-of-elliptic-curves/separable-isogeny-with-prescribed-kernel.md)
- [Supersingular l-isogeny graphs](../../../../ComputerScience/cryptography/public-key/isogeny-and-lattice-foundations/supersingular-isogenies-and-quaternion-orders/supersingular-isogeny-graph.md)

## Proof depends on

- [Two different equal-length paths without backtracking between supersingular curves give a non-scalar endomorphism](distinct-equal-length-paths-give-a-non-scalar-endomorphism.md)
- [Counting subgroups of prime-power order in the torsion of an elliptic curve](number-of-cyclic-subgroups-of-prime-power-torsion.md)
- [Supersingularity is an isogeny invariant](../isogenies-of-elliptic-curves/supersingularity-is-an-isogeny-invariant.md)
- [Multiplication by m has degree m squared](../isogenies-of-elliptic-curves/degree-of-multiplication-by-m.md)
- [Supersingular curves have only the automorphisms plus or minus one when p is 1 mod 12](../../elliptic-curves-over-finite-fields/supersingular-elliptic-curves/supersingular-automorphisms-when-p-is-one-mod-twelve.md)
- [Frobenius factorization and separability of isogenies](../isogenies-of-elliptic-curves/frobenius-factorization-of-an-isogeny.md)
- [The kernel of a nonzero isogeny has order its separable degree](../isogenies-of-elliptic-curves/kernel-order-equals-separable-degree.md)
- [Degrees of isogenies multiply under composition](../isogenies-of-elliptic-curves/degree-is-multiplicative.md)
- [Existence and uniqueness of the dual isogeny](../isogenies-of-elliptic-curves/dual-isogeny.md)
- [Composition, sum and double-dual rules for dual isogenies](../isogenies-of-elliptic-curves/properties-of-the-dual-isogeny.md)
- [Discriminant bound for a nonnegative integral quadratic without adjacent zeros](../../elliptic-curves-over-finite-fields/hasse-bound/sq-le-four-mul-of-quadratic-nonnegative.md)
- [Supersingular $j$-invariants and geometric isomorphism classes](../../elliptic-curves-over-finite-fields/supersingular-elliptic-curves/number-of-supersingular-j-invariants.md)
- [The Deuring correspondence between supersingular curves and maximal orders](../../../../ComputerScience/cryptography/public-key/isogeny-and-lattice-foundations/supersingular-isogenies-and-quaternion-orders/deuring-correspondence.md)
- [The quaternion algebra ramified at p and infinity and its maximal orders](../../../../ComputerScience/cryptography/public-key/isogeny-and-lattice-foundations/supersingular-isogenies-and-quaternion-orders/quaternion-algebra-bp.md)
- [Fundamental discriminant](../../../../NumberTheory/congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/is-fundamental-discriminant.md)
- [A fundamental discriminant that is a square in a quadratic field is its discriminant](../../../../NumberTheory/algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-orders-over-the-integers/discr-eq-of-sq-eq-fundamental.md)
- [Quadratic Dirichlet character of a fundamental discriminant](../../../../NumberTheory/congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/quadratic-dirichlet-character.md)
- [Decomposition of rational primes in a quadratic field](../../../../NumberTheory/algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-field-prime-decomposition.md)
- [Base change to a finite completion as a product of completions](../../../../NumberTheory/algebraic-number-theory/discriminants-ramification/completions-of-number-fields-at-finite-places/the-finite-place-completion-tensor-product/completion-tensor-product-alg-equiv.md)
- [A product basis for the tensor product of free modules](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/basis.md)
- [Every division ring is a domain](../../../../Algebra/associative-algebras/embedding-domains-in-skew-fields/division-rings-are-domains.md)

## Remarks

The source's claims beyond the statement above.

Charles, Goren and Lauter give this example for $\ell=2$ (cycles of length $2$, plus loops). Costache, Feigon, Lauter, Massierer and Puskás state the weaker claim that $p\equiv1\pmod{420}$ excludes double edges, which drops the loop condition at $\mathbb{Q}(\sqrt{-2})$.

## Sources

- Denis X. Charles, Eyal Z. Goren, Kristin E. Lauter, "Cryptographic Hash Functions from Expander Graphs", *Journal of Cryptology* 22 (2009) 93–113, [doi:10.1007/s00145-007-9002-x](https://doi.org/10.1007/s00145-007-9002-x), Section 5.3.4.
- Anamaria Costache, Brooke Feigon, Kristin Lauter, Maike Massierer, Anna Puskás, "Ramanujan graphs in cryptography", in *Research Directions in Number Theory (Women in Numbers IV)*, Association for Women in Mathematics Series 19, Springer (2019) 1–40, [doi:10.1007/978-3-030-19478-9_1](https://doi.org/10.1007/978-3-030-19478-9_1); numbers from arXiv:1806.05709v2, Remark 2.4.
- John Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021), [doi:10.1007/978-3-030-56694-4](https://doi.org/10.1007/978-3-030-56694-4); numbers from the author's corrected edition v.1.0.7u, [author's copy](https://jvoight.github.io/quat-book.pdf), Proposition 14.6.7 and Theorem 42.1.9.
- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected version 2.0 of Chapter 9, [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf) (numbering of the extended version), Theorem 9.9.3.
