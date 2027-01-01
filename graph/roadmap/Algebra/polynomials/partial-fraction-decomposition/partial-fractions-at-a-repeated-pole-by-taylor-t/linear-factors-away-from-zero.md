# Computing the local numerator from the other linear factors

Let $K$ be algebraically closed. Choose pairwise distinct nonzero $a_1,\ldots,a_k\in K$, positive integers $m_0,m_1,\ldots,m_k$, and a polynomial $N\in K[t]$. Set

$$D=t^{m_0}\prod_{i=1}^k(t-a_i)^{m_i}.$$

For each $i$ define a polynomial of degree less than $m_0$ by

$$s_i(t)=(-1)^{m_i}\sum_{j=0}^{m_0-1}\binom{m_i-1+j}{j}\frac{t^j}{a_i^{m_i+j}}.$$

With $[\;]_{<m_0}$ denoting truncation just before degree $m_0$, the numerator over $t^{m_0}$ is

$$t^{m_0}\operatorname{Frac}(N/D,t^{m_0})=\bigl[N(t)\,s_1(t)\cdots s_k(t)\bigr]_{<m_0}.$$

Each $s_i$ represents the first $m_0$ coefficients of $1/(t-a_i)^{m_i}$. Truncating the individual factors does not remove the need to truncate their product with $N$.

## Depends on

- [The numerator at zero from a truncated power series](truncating-the-regular-factor.md), for $\operatorname{Frac}(N/D,t^{m_0})$ and the truncation $[\;]_{<m_0}$.
- [Generating function of shifted binomial coefficients](../../../../NumberTheory/linear-recurrences/second-order-sequences/hyper-leonardo-numbers/choose-add-power-series-mul-one-sub-pow.md), for the binomial coefficients in an inverse power.
- [Field](../../../rings-and-fields/field.md)
- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Polynomial fractions with regular denominators](../../../../FieldTheory/transcendental-extensions/rational-functions-over-a-commutative-ring/total-fractions.md), here over a field, for $N/D$.
- [Binomial coefficients by recursion](../../../zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/graph-products-of-root-distances/binomial-coefficient-recursion.md)

## Proof depends on

- [The numerator at zero from a truncated power series](truncating-the-regular-factor.md)
- [Generating function of shifted binomial coefficients](../../../../NumberTheory/linear-recurrences/second-order-sequences/hyper-leonardo-numbers/choose-add-power-series-mul-one-sub-pow.md), with exponent $m_i$ and variable $t/a_i$, after mapping the integer coefficients to $K$.
- [Binomial coefficients at complementary indices](../../../zeros-of-polynomials/l1-norm-and-root-bounds-for-polynomials/sparse-coefficient-bounds-from-mahler-measure/binomial-coefficients-at-complementary-indices.md), for $\binom{j+m_i-1}{m_i-1}=\binom{m_i-1+j}{j}$.
- [Changing the coefficients of a formal power series](../../../../RingTheory/formal-power-series/power-series-quotients-and-subrings/integral-roots-of-unit-power-series/coefficient-map.md), here from $\mathbb Z$ to $K$.
- [Evaluation from ordinary power series to Hahn series](../../../../RingTheory/formal-power-series/hahn-series/power-series-evaluation-in-hahn-series/evaluation-homomorphism.md), here with exponents in $\mathbb N$, for the value of a series at $t/a_i\in K[[t]]$.
- [A product coefficient from two finite lower sets](../../multivariate-polynomials-and-their-coefficients/truncation-on-finite-sets-of-monomials/a-product-coefficient-from-two-truncations.md), here in one variable with both sets equal to $\{0,\ldots,m_0-1\}$.

## Sources

- Guoce Xin, [*The Ring of Malcev-Neumann Series and the Residue Theorem*](https://arxiv.org/pdf/math/0405133v1), Ph.D. dissertation, Brandeis University, May 2004, §2-4, the series expansion on p. 82 and Corollary 2-4.15, p. 83.
