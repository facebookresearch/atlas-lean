# Splitting field of a family of real radical binomials

**Lemma (Carr and O’Sullivan, proof of Theorem 1.1, §2, p. 3).** Let $K$ be a subfield of $\mathbb R$ and let $b_1,\ldots,b_s$ be a nonempty finite list of distinct nonzero real numbers. For each $i$, let $n_i$ be the least positive integer such that $b_i^{n_i}\in K$, assuming such an integer exists. Put $n=\operatorname{lcm}(n_1,\ldots,n_s)$, and let $\zeta\in\mathbb C$ be a primitive $n$-th root of unity. The splitting field in $\mathbb C$ over $K$ of

$$\prod_{i=1}^{s}(X^{n_i}-b_i^{n_i})$$

is $K(b_1,\ldots,b_s,\zeta)$, the field generated over $K$ by the listed radicals and $\zeta$.

## Depends on

- [Subfield](../../../../../Algebra/rings-and-fields/subfield.md) specifies the inclusion of $K$ in $\mathbb R$.
- [Every polynomial over a field has a splitting field](../../../../extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md) supplies the splitting field of the product.

## Sources

- Richard Carr and Cormac O’Sullivan, [*On the linear independence of roots*](https://doi.org/10.1142/S1793042109002018), *Int. J. Number Theory* **5** (2009), no. 1, 161–171. [arXiv:math/0703522v2](https://arxiv.org/pdf/math/0703522v2), §2, p. 3, proof of Theorem 1.1, the paragraph introducing the splitting field and describing its roots of unity.
