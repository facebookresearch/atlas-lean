# A gcd splits a square-free modulus using its fixed algebra

Let $F$ have order $q=p^w$, with $p$ prime and $w\ge1$, and let $f\in F[X]$ be monic and square-free with at least two distinct irreducible factors. Draw $\beta$ uniformly from $B_f$. Define a polynomial over $F$ by

$$
M(T)=\begin{cases}
\displaystyle\sum_{j=0}^{w-1} T^{2^j}, & p=2,\\
T^{(q-1)/2}-1, & p>2.
\end{cases}
$$

Take the representative $h$ of $M(\beta)$ of degree below $\deg(f)$ (allowing $h=0$), and take the monic gcd of $h$ and $f$. The probability that this gcd is neither $1$ nor $f$ is at least $1/2$ in characteristic two and at least $4/9$ in odd characteristic.

## Depends on

- [The Berlekamp subalgebra](fixed-subalgebra.md)
- [Chinese remainder coordinates of the Berlekamp subalgebra](chinese-remainder-coordinates.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [A uniform Berlekamp element has independent scalar coordinates](uniform-residue-coordinates.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Uniform distribution on a finite type](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)

## Proof depends on

- [A uniform Berlekamp element has independent scalar coordinates](uniform-residue-coordinates.md)
- [Chinese remainder coordinates of the Berlekamp subalgebra](chinese-remainder-coordinates.md)
- [Chinese remainder theorem as an algebra isomorphism](../../../RingTheory/ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/quotient-inf-alg-equiv-pi-quotient.md)
- [A finite subgroup of the units of an integral domain is cyclic](../../../GroupTheory/group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md)

## Expansion

Shoup’s splitting estimate uses surjectivity of the absolute trace in characteristic two and counting squares in the nonzero multiplicative group in odd characteristic. It also identifies which irreducible factors occur in the gcd from the zero coordinates; these probability and gcd steps remain to be connected.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (16 June 2008), §20.5, Stage 2, pp. 540–541; §20.4.2, equations (20.4)–(20.5) and the probability calculation, pp. 532–536.
