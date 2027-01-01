# Counting irreducibles with prescribed trace and subtrace

Let $q=2^k$ with $k\ge 1$, and let $n\ge 2$. For $t,s\in\mathbb F_q$, write $P(n,t,s)$ for the number of monic irreducible polynomials in $\mathbb F_q[X]$ of degree $n$ whose coefficients at $X^{n-1}$ and $X^{n-2}$ are $t$ and $s$, respectively. These coefficients are called the trace and the subtrace of the polynomial.

For $r\ge 1$ and $\beta\in\mathbb F_{q^r}$, set $b_i=\beta^{q^i}$ for $0\le i<r$. Let $F(r,t,s)$ count the elements $\beta$ satisfying

$$
\sum_{i=0}^{r-1} b_i=t,\qquad \sum_{0\le i<j<r} b_i b_j=s.
$$

Both sums use all $r$ indexed conjugates, even if some coincide. In particular $F(1,t,s)=1$ if $s=0$ and $F(1,t,s)=0$ otherwise: the first sum then equals $\beta$ and the second is empty.

Write $\mu$ for the integer Möbius function. For every $s\in\mathbb F_q$, the zero-trace count is given by

$$
nP(n,0,s)=\sum_{\substack{d\mid n\\d\ \mathrm{odd}}}\mu(d)\bigl(F(n/d,0,s)-E(n,d)\bigr),
\qquad E(n,d)=\begin{cases}q^{n/(2d)-1},&n\ \mathrm{even},\\0,&n\ \mathrm{odd}.\end{cases}
$$

For $t\in\mathbb F_q^\times$ and $s\in\mathbb F_q$, the formula instead is

$$
nP(n,t,s)=\sum_{\substack{d\mid n\\d\equiv1\pmod 4}}\mu(d)F(n/d,t,s)
+\sum_{\substack{d\mid n\\d\equiv3\pmod 4}}\mu(d)F(n/d,t,s+t^2).
$$

The divisor sums are over positive integers. The shift $s+t^2$ is computed in $\mathbb F_q$, while the counts and Möbius sums are integers.

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md) supplies the fields used here; for $\mathbb F_{q^r}/\mathbb F_q$, the first $r$ powers of $z\mapsto z^q$, starting at the identity, give the Galois automorphisms (`FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow`).
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) supplies the coefficients of a polynomial, here with coefficient field $\mathbb F_q$.
- The [Möbius function](../../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md) gives the signed weights $\mu(d)$.
- [Monic irreducible polynomials](../../../../../NumberTheory/function-fields/prime-factors-of-given-multiplicity-in-h-free-po/monic-irreducible.md) gives the class of polynomials counted here, restricted by degree and by their coefficients at $X^{n-1}$ and $X^{n-2}$.

## Proof depends on

- Each monic irreducible of degree $e\mid n$ contributes its $e$ distinct roots in the grouping on pp. 3–4 of v4, and repeating their Frobenius orbit $d=n/e$ times changes the first two symmetric sums $(u,v)$ to $(du,dv+\binom{d}{2}u^2)$ by coefficient multiplication in [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md).
- Ri, Myong, Kim and Rim apply the generalized divisor inversion of Cattell, Miers, Ruskey, Sawada and Serra to the resulting multiplicities, distinguishing the repetition counts modulo four (v4, pp. 3–5).

## Expansion

Formalize Theorem 1 with separate polynomial and element counts, and express the even-degree correction only for odd divisors of $n$.

## Sources

- Won-Ho Ri, Gum-Chol Myong, Ryul Kim and Chang-Il Rim, [*The number of irreducible polynomials over finite fields of characteristic 2 with given trace and subtrace*](https://doi.org/10.1016/j.ffa.2014.04.003), *Finite Fields and Their Applications* **29** (2014), 118–131. Locators for [arXiv:1304.0521v4](https://arxiv.org/pdf/1304.0521v4): coefficient and element definitions on pp. 2–3; Theorem 1 on p. 3; proof sketch on pp. 3–5. The authors credit Cattell, Miers, Ruskey, Sawada and Serra with the earlier count over $\mathbb F_2$ and the generalized Möbius inversion used here.
