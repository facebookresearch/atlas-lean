# The Hawaii bounds for a real polynomial's logarithmic derivative

Let $p\in\mathbb R[x]$ be nonconstant. Write $2m$ for the number of nonreal complex roots of $p$ and $2m_1$ for the number of nonreal complex roots of its derivative $p'$, in both cases counting multiplicities. Form the rational function

$$
Q=\left(\frac{p'}{p}\right)'=\frac{p p''-(p')^2}{p^2}.
$$

Let $Z_{\mathbb R}(Q)$ count the real zeros of this rational function with their multiplicities: count the zeros of its reduced numerator, not its poles. In particular, a zero of the displayed numerator at a pole of $Q$ does not count. Then

$$
2m-2m_1\ \le\ Z_{\mathbb R}(Q)\ \le\ 2m.
$$

There is no simplicity assumption on the roots of $p$. The upper bound is the original Hawaii conjecture, proved by Tyaglov; the lower bound also uses the nonreal roots of $p'$.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here for a polynomial with real coefficients and its ordinary derivatives.
- [Multiplicity of a root of $f = w$](../../../Analysis/complex-analysis/entire-functions/value-distribution-and-zeros/tur-n-s-three-value-problem/root-mult.md), with $w=0$ at points where the function is holomorphic, and [A polynomial over an integral domain has at most as many roots as its degree](../card-roots-le-degree.md), for the finite polynomial root counts with multiplicity.
- Tyaglov, Notation 1.6 and (1.6) (v3, pp. 4, 7), specify the counts and the meromorphic logarithmic-derivative expression, with the convention on p. 7 excluding constant polynomials here.

## Proof depends on

- [Rolle's theorem](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/rolle-theorem.md) gives the intervening derivative zeros used in Tyaglov's interval counts (§1.1, v3, p. 5).
- Tyaglov's Theorem 3.16, (3.78) (v3, p. 44), compares the zero counts for a function and its derivative under property A (Definitions 1.23–1.24, p. 11); the proof of Theorem 4.1 explains why the lower bound does not require property A (p. 45).
- Theorem 1.25 and (1.12) (v3, p. 11) give an exponential factor that preserves $Q$ and permits a strict decrease in the nonreal root count after differentiation when $Q$ has real zeros, as used in the proof on pp. 46–47.

## Expansion

Formalize the polynomial case of (4.1), counting zeros of the rational function after cancellation and retaining multiplicities on both sides.

## Sources

- Mikhail Tyaglov, [*On the number of real critical points of logarithmic derivatives and the Hawaii conjecture*](https://doi.org/10.1007/s11854-011-0011-1), *Journal d'Analyse Mathématique* **114** (2011), 1–62. Locators for [arXiv:0902.0413v3](https://arxiv.org/pdf/0902.0413v3): polynomial Hawaii conjecture, p. 2; Proposition 1, p. 3; Notation 1.6, p. 4; (1.6) and convention, p. 7; Theorem 4.1, (4.1) and proof, pp. 45–47, specialized here to polynomials.
