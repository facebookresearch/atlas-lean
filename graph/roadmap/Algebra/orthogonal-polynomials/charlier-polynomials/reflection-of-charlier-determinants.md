# Reflection identity for Charlier determinants

For $a\ne0$ use the Charlier polynomials with leading coefficient $1/n!$:

$$
c_n^a(x)=\sum_{j=0}^{n}\frac{(-a)^{n-j}}{(n-j)!}\binom{x}{j},\qquad n\ge0.
$$

Here $\binom{x}{j}=x(x-1)\cdots(x-j+1)/j!$, with $\binom{x}{0}=1$. For a nonempty finite set $F=\{f_1<\cdots<f_k\}$ of nonnegative integers, define

$$
C_F^a(x)=\det\bigl[c_{f_i}^a(x+j-1)\bigr]_{1\le i,j\le k}.
$$

Write $M=\max F$ and put

$$
I(F)=\{0,\ldots,M\}\setminus\{M-f:f\in F\},\qquad w(F)=\sum_{f\in F}f-\binom{k}{2}.
$$

With the same increasing row order for $I(F)$ and the empty determinant equal to $1$, the following identity holds as a polynomial in $x$:

$$
C_F^a(x)=(-1)^{w(F)}C_{I(F)}^{-a}(-x).
$$

## Depends on

- The [Product formula for generalized falling factorials](../../../Combinatorics/stirling-bell-eulerian/generalized-stirling-numbers/hsu-shiue-generalized-stirling-numbers/generalized-falling-factorial-eq-prod.md) with step $1$ gives the numerator of $\binom{x}{j}$ in the Charlier normalization (3.1) (v1, p. 7).
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md) supplies the determinant in (1.3); (2.5)–(2.6) specify the weight and the reflected complement (v1, pp. 3, 5–6).

## Proof depends on

- The forward difference (3.5) and column operations in (3.11) reduce an index set containing zero to a positive index set or the empty determinant (v1, pp. 6–8).
- Lemma 2.1 and (3.9)–(3.12) compare two determinant formulas for polynomials orthogonal to the same transformed measure, using uniqueness up to a scalar (v1, pp. 5, 7–9). The orthogonality of the second formula (3.10) for the Krall–Charlier measure (3.7) comes from Theorem 1.1 of the Durán–de la Iglesia paper credited below (v1, p. 8).
- The recurrence (3.3), the difference equation (3.4), the duality (3.6), norm identities (3.15)–(3.19) and Vandermonde product (3.21) give the successive-value relation (3.20) and its initial value at zero (v1, pp. 7–11).
- Guillermo P. Curbera and Antonio J. Durán rely, in this proof, on Antonio J. Durán and Manuel D. de la Iglesia, *Constructing bispectral orthogonal polynomials from the classical discrete families of Charlier, Meixner and Krawtchouk*, *Constructive Approximation* **41** (2015), 49–91 (not read; unverified), their reference 13: its Theorem 1.1 gives the orthogonality of (3.10) used in (3.12) (v1, p. 8); its Lemma 4.2 and the last formula of that lemma's proof, p. 66, give (3.17) (v1, p. 9); its identities (4.13) and (4.15) give (3.22), which proves (3.19) (v1, p. 10); and its Lemma 2.1 gives the case $n=0$ of (3.19) (v1, p. 11).
- [A polynomial over an integral domain has at most as many roots as its degree](../../zeros-of-polynomials/card-roots-le-degree.md) extends agreement at the nonnegative integers to a polynomial identity in $x$, and the proof removes the auxiliary nonvanishing assumptions on $a$ by analyticity (v1, p. 8).

## Expansion

Formalize Theorem 1.1 for the Charlier determinants in (1.3), including the weight-dependent sign.

## Sources

- Guillermo P. Curbera and Antonio J. Durán, [*Invariance properties of Wronskian type determinants of classical and classical discrete orthogonal polynomials*](https://doi.org/10.1016/j.jmaa.2019.01.078), *Journal of Mathematical Analysis and Applications* **474** (2019), no. 1, 748–764. Locators for [arXiv:1612.07530v1](https://arxiv.org/abs/1612.07530v1): (1.3)–(1.4) and Theorem 1.1, p. 3; (2.5)–(2.6), pp. 5–6; (3.1), p. 7; proof of Theorem 1.1, pp. 8–11.
