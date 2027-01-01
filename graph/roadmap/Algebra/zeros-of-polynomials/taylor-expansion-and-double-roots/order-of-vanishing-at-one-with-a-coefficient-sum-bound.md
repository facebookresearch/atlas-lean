# Order of vanishing at one with a coefficient sum bound

Fix an integer $n\ge 1$ and a real number $L$ with $1/2<L\le 1$. Consider two extremal quantities for complex polynomials.

Let $\kappa_1(n,L)$ be the largest nonnegative integer $k$ for which some nonzero $P(x)=\sum_{j=0}^n a_j x^j$ satisfies both $(x-1)^k\mid P(x)$ and

$$
|a_0|\ge L\sum_{j=1}^n |a_j|.
$$

Let $\mu_\infty(n,L)$ be the smallest degree of a polynomial $Q\in\mathbb C[x]$ satisfying

$$
|Q(0)|>\frac{1}{L}\max_{1\le j\le n}|Q(j)|.
$$

The coefficient sum omits the constant term of $P$; the maximum uses the integer sample points $1,\ldots,n$ and excludes the point $0$.

In this range of $L$, the bounds are

$$
\frac{1}{5}\sqrt{n(1-L)}-1
\ \le\ \kappa_1(n,L)
\ \le\ \mu_\infty(n,L)
\ \le\ \sqrt{n(1-L)}+1.
$$

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) supplies the coefficient representation over $\mathbb C$; [L1 norm as a sum over the support](../l1-norm-and-root-bounds-for-polynomials/l1-norm-def.md) applies here to $P-a_0$ with the complex modulus.
- Order at $1$ means divisibility by powers of $x-1$; [Double root criterion in divisibility form](sq-dvd-iff-eval-and-derivative-eval-eq-z.md) treats the power $k=2$.
- [Maximum vanishing order under a coefficient sum bound](maximum-vanishing-order-under-a-coefficient-sum-bound.md)
- [Minimum degree for strict separation on integer samples](minimum-degree-for-strict-separation-on-integer-samples.md)

## Proof depends on

- Lemma 3.4 (v1, pp. 4, 8–9) constructs a polynomial meeting the coefficient constraint with enough vanishing at $1$ to give the lower bound when $L<1$.
- Lemma 3.5 (v1, p. 4) expresses divisibility by $(x-1)^k$ as the vanishing of $\sum_{j=0}^n a_j S(j)$ for every test polynomial $S$ of degree less than $k$.
- Lemma 3.6 (v1, pp. 5, 9) applies Hölder's inequality to these sums to compare the attainable order with the least degree of a separating test polynomial.
- Lemma 3.10 (v1, pp. 5, 10) uses a rescaled first-kind Chebyshev polynomial for $n>1$ and $1<1/L<2$, with the interval estimate in [Bound for the monic Chebyshev polynomial on the interval](../../../Analysis/approximation-theory/minimax-property-of-the-chebyshev-polynomials/abs-eval-chebyshev-monic-le.md) adjusted for its leading coefficient.
- [Vanishing at one and coefficient moment identities](vanishing-at-one-and-coefficient-moment-identities.md)
- [Real polynomial witness for a lower bound on vanishing order](real-polynomial-witness-for-a-lower-bound-on-vanishing-order.md)

## Expansion


The two extremal definitions isolate the coefficient constraint and the strict sample inequality. The coefficient-moment criterion and the real-polynomial witness supply the starting points for the comparison and the lower bound, respectively. Derive the comparison from the moment criterion, turn the witness estimate into the stated lower bound for $L<1$, establish the upper bound with the rescaled Chebyshev separator for $n>1$, and handle $n=1$ and $L=1$ separately.

## Sources

- Tamás Erdélyi, [*Coppersmith–Rivlin type inequalities and the order of vanishing of polynomials at 1*](https://doi.org/10.4064/aa8129-11-2015), *Acta Arithmetica* **172** (2016), no. 3, 271–284. Locators for [arXiv:1406.2560v1](https://arxiv.org/abs/1406.2560v1): definitions on pp. 2–3; Theorem 2.2, first regime, p. 3; Lemmas 3.4–3.6 and 3.10, pp. 4–5; proofs on pp. 8–11.
- Mathlib, [`Polynomial.rootMultiplicity`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Div.lean#L493-L507), for the order at a root of a nonzero polynomial.
