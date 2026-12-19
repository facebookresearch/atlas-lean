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

- Prove that when $p=2$, the absolute trace $\operatorname{Tr}_{F/\mathbf F_2}:F\to\mathbf F_2$, where $\mathbf F_2$ is the field with two elements and $\operatorname{Tr}_{F/\mathbf F_2}(a)=\sum_{j=0}^{w-1}a^{2^j}$, is surjective (used without proof in Shoup, 2008, Section 20.4.2, p. 532).
- Prove that when $p>2$, exactly $(q-1)/2$ elements $a\in F\setminus\{0\}$ satisfy $a^{(q-1)/2}=1$ (Shoup, 2008, Section 20.4.2, p. 536).
- Prove that if $f=\prod_{i=1}^r f_i$ with distinct monic irreducible polynomials $f_i$ and $(b_1,\ldots,b_r)\in F^r$ are the [Chinese remainder coordinates](chinese-remainder-coordinates.md) of $\beta$, then $\gcd(h,f)=\prod_{i:\,M(b_i)=0}f_i$, with an empty product equal to $1$ (used without proof in Shoup, 2008, Section 20.5, Stage 2, p. 541).
- Prove that when $p=2$ and $r\ge2$, for mutually independent elements $b_1,\ldots,b_r$ each [uniformly distributed](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md) over $F$, the probability that the $M(b_i)$ are all $0$ or all $1$ is at most $1/2$ (stated without proof in Shoup, 2008, Section 20.4.2, pp. 532–533).
- Prove that when $p>2$ and $r=2$, for mutually independent elements $b_1,b_2$ each [uniformly distributed](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md) over $F$, the probability that $M(b_1)$ and $M(b_2)$ are both zero or both nonzero is at most $5/9$ (Shoup, 2008, Section 20.4.2, p. 536).
- Prove that when $p>2$, for every $r\ge2$ and mutually independent elements $b_1,\ldots,b_r$ each uniformly distributed over $F$, the probability that the $M(b_i)$ are all zero or all nonzero is at most its value for $r=2$ (stated without proof in Shoup, 2008, Section 20.4.2, p. 536).

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (16 June 2008), §20.5, Stage 2, pp. 540–541; §20.4.2, equations (20.4)–(20.5) and the probability calculation, pp. 532–536.
