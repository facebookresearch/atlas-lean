# A Boolean quotient test for strongly nil-clean rings

Let $R$ be an associative ring with identity, not necessarily commutative. Write $J(R)$ for its Jacobson radical, the intersection of its maximal left ideals. The following are equivalent:

1. Every $a\in R$ admits a decomposition $a=e+u$ with $e^2=e$, $u$ nilpotent, and $eu=ue$. This is the *strongly nil-clean* property.
2. The ideal $J(R)$ is nil, and $R/J(R)$ is a subdirect product of copies of the two-element field $\mathbb F_2$.

In (2), *nil* means that for each $u\in J(R)$ there is a positive integer $k$ with $u^k=0$. The exponent can depend on $u$; the condition is not that a single power of the ideal vanishes. *Subdirect product* means that there is a set $I$ and an injective unital ring map

$$R/J(R)\longrightarrow\prod_{i\in I}\mathbb F_2$$

whose composite with each coordinate projection is surjective. The map need not be onto the full product. The empty subdirect product is the zero ring. It is the quotient that is Boolean here, not necessarily $R$ itself.

## Depends on

- [Ring with identity](../ring-with-identity.md)
- [Idempotent element for a multiplication](../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotent-element.md)
- [Nil left ideal](../../associative-algebras/k-the-s-conjecture/is-nil-left-ideal.md)
- [The Jacobson radical is the intersection of the maximal left ideals](../../../RepresentationTheory/representations-of-groups/modular-representations-of-finite-groups/jacobson-radical-as-intersection-of-maximal-left-ideals.md)
- [The canonical homomorphism to a congruence quotient](../ring-congruences-and-quotient-homomorphisms/projection.md), for the quotient by the congruence $x\sim y$ when $x-y\in J(R)$.
- [Field](../field.md)
- [Direct products of algebras](../../algebraic-identities/undecidable-properties-of-finite-algebras/direct-products-of-algebras.md), with the ring operations and constants.
- [Subdirect products of algebras](../../algebraic-identities/undecidable-properties-of-finite-algebras/subdirect-products-of-algebras.md)
- [Boolean ring](boolean-ring.md)

## Proof depends on

- [Strong nil cleanness and the Jacobson radical](jacobson-radical-test-for-strong-nil-cleanness.md)
- [A Boolean ring is a subdirect product of two-element fields](subdirect-product-of-two-element-fields.md)
- [Identities are preserved by isomorphic copies, subalgebras, homomorphic images and direct products](../../algebraic-identities/undecidable-properties-of-finite-algebras/identities-are-preserved-by-class-operators.md), for $x^2=x$ in subalgebras of nonempty products.

## Related results

- [A complete family of central idempotents splits a semiring](../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/central-idempotents-split-a-semiring.md), for a full product under a different hypothesis.

## Sources

- Peter Vassilev Danchev and Tsit-Yuen Lam, [*Rings with unipotent units*](https://doi.org/10.5486/PMD.2016.7405), *Publicationes Mathematicae Debrecen* **88** (2016), nos. 3–4, 449–466, Theorem 4.3(4) and (5), pp. 461–462, for the radical test with Boolean quotient.
- V. Swaminathan, [*On Foster’s Boolean Like Rings*](https://da.lib.kobe-u.ac.jp/da/kernel/E0001554/E0001554.pdf), *Mathematics Seminar Notes* **8** (1980), no. 2, 347–367, §3, p. 352, the observation about Boolean rings before Theorem 3.1, for the field factors.
- S. Burris and H. P. Sankappanavar, [*A Course in Universal Algebra*](https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra2012.pdf), Millennium Edition, 2012 update, Chapter II, Definition 7.8 (p. 53) and Definition 8.1 (p. 57), for the product and the empty subdirect representation.
- Alexander Diesl, [*Sums of commuting potent and nilpotent elements in rings*](https://doi.org/10.1142/S021949882350113X), *Journal of Algebra and Its Applications* **22** (2023), no. 5, Article 2350113, Theorem 5.8 with $n=1$ (one idempotent summand, prime $2$). The [institutional copy](https://repository.wellesley.edu/_flysystem/fedora/2023-11/9006-Extracted%20Text.txt) is cited for Definition 2.4 and Remark 2.5 on p. 5, the empty product on p. 18, and Lemma 5.6 and Theorem 5.8 on p. 19 (not read; unverified).
