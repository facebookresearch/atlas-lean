# Nonzero power sums over finite rings of characteristic two

Let $R$ be a finite ring with identity of characteristic exactly $2$, not necessarily commutative. For an integer $k\ge 1$, set

$$S_k(R)=\sum_{r\in R}r^k.$$

Up to ring isomorphism, the following are all the cases in which $S_k(R)$ is nonzero. Each value is given in the indicated ring.

- **Finite field.** For $R=\mathbb F_q$, where $q=2^e$ and $e\ge1$, the value is $1$ if $q-1$ divides $k$.
- **Full matrix ring.** For $R=M_2(\mathbb F_2)$, the value is the identity matrix $I_2$ if $k>1$ and $k\equiv 0,1,5\pmod 6$.
- **Dual numbers.** For $R=\mathbb F_2[\varepsilon]/(\varepsilon^2)$, the value is the residue class of $\varepsilon$ if $k>1$ is odd.
- **Upper triangular matrices.** For the ring of all upper triangular $2\times2$ matrices over $\mathbb F_2$, the value is $E_{12}=\left(\begin{smallmatrix}0&1\\0&0\end{smallmatrix}\right)$ if $k>1$ is odd.

For every other ring or exponent under these hypotheses, $S_k(R)=0$.

## Depends on

- [Ring with identity](../../../rings-and-fields/ring-with-identity.md), with $1\ne0$ and $1+1=0$ here.
- [Sum over a finite set](../../sums-and-products-over-finite-sets/sum.md), taken over every element, not only the units.
- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md), for the fields of order $2^e$.

## Proof depends on

- [Artin–Wedderburn decomposition of a semisimple algebra](../../../associative-algebras/simple-and-semisimple-rings/artin-wedderburn.md), for the matrix factors of the semisimple quotient in Khare–Tikaradze, Proposition 2.5. Its finite division rings are fields.
- [The Jacobson radical of an Artinian ring is nilpotent](../../../../RingTheory/noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-jacobson-radical-nilpotent.md): the proof uses the noncommutative version for left Artinian rings identified in that page’s Remarks.
- [Power sums on direct products of finite rings](power-sums-on-direct-products.md), which rules out products of two nonzero rings of characteristic two.
- [Power-sum vanishing when the Jacobson radical has dimension at least two](power-sums-vanish-for-large-jacobson-radical.md), which reduces the radical analysis to dimensions zero and one.

## Expansion


Use Proposition 2.5 of Khare–Tikaradze to restrict the possible rings. For the values, use the finite-field sum (1.1), the full-matrix formula recalled in Theorem 1.2, and the two computations in Proposition 2.6. In the field case the source’s $-1$ equals $1$ in characteristic two.

The [direct-product formula](power-sums-on-direct-products.md) rules out a decomposition into two nonzero factors, since both have even cardinality. The [radical-dimension lemma](power-sums-vanish-for-large-jacobson-radical.md) rules out Jacobson radicals of dimension at least two. The remaining structural steps are the radical-zero case, using Artin–Wedderburn and Theorem 1.2, and the one-dimensional radical case in Khare–Tikaradze, Proposition 2.5, pp. 5–6. For the surviving rings, the values come from equation (1.1), p. 1, for finite fields; Theorem 1.2, p. 2, for full matrix rings; and Proposition 2.6, p. 6, for the dual numbers and upper triangular matrices.

## Related results

- [Power-sum criterion for distinct elements of a finite field](../../../../FieldTheory/finite-fields/polynomials-over-finite-fields/permutation-polynomials/injective-iff-sum-pow-eq.md), which tests a list of field elements rather than classifying finite rings.

## Sources

- Apoorva Khare and Akaki Tikaradze, [*A Carlitz–von Staudt type theorem for finite rings*](https://doi.org/10.1016/j.laa.2018.05.035), *Linear Algebra and its Applications* **568** (2019), 106–126. Locators refer to the [4 June 2018 author manuscript](https://math.iisc.ac.in/~khare/papers/waring.pdf): equation (1.1), p. 1; Theorem 1.3, equation (1.5), p. 2, specialized to characteristic two; Propositions 2.5–2.6, pp. 5–6.
- The full-matrix case is due to J. V. Brawley, L. Carlitz and J. Levine, *Power sums of matrices over a finite field*, §3, as recalled by Khare–Tikaradze in Theorem 1.2, manuscript p. 2.
