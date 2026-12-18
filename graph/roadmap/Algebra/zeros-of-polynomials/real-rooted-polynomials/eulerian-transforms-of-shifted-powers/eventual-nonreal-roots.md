# Eulerian transforms of scaled powers eventually have nonreal roots

Let $A_0(t)=1$. For $k\ge1$, let $A_k(t)$ enumerate permutations of $\{1,\ldots,k\}$ by their number of weak excedances:

$$A_k(t)=\sum_{\sigma\in S_k}t^{|\{i:\sigma(i)\ge i\}|}.$$

Define $\mathcal A:\mathbb R[t]\to\mathbb R[t]$ by real linearity and $\mathcal A(t^k)=A_k(t)$. In this convention $A_1(t)=t$; fixed points are included in the exponent.

For every real $x>0$ there is a positive integer $N$, which may depend on $x$, such that for every integer $n\ge N$ the polynomial

$$\mathcal A\!\left(\left(1+\frac{x}{n}t\right)^n\right)$$

has a nonreal zero. This rules out preservation of real-rootedness even for inputs with nonnegative coefficients and a single repeated negative root: here the input root is $-n/x$.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Linear map](../../../modules/linear-map.md)
- [Real-rooted polynomials](../is-real-rooted.md)
- [Number of excedances](../../../../Combinatorics/stirling-bell-eulerian/eulerian-numbers/associated-stirling-eulerian-numbers/excedance-count.md), for strict excedances; the weak count used here adds the fixed points.

## Proof depends on

- [Newton's inequalities](../../../../Combinatorics/permutations/permutation-statistics/fixed-points-of-permutations-with-k-cycles/newton-inequality-of-real-roots.md), for the contradiction argument of §2. Writing the output as $\sum_k a_{nk}t^k/k!$, real-rootedness and nonnegative coefficients give $a_{nk}^2\ge a_{n,k-1}a_{n,k+1}$. With $a_{n0}=1$ this bounds $a_{nk}$ by $a_{n1}^k$, where $a_{n1}=(1+x/n)^n-1$.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../../Analysis/sequences-and-series/convergence/sequences-and-series-of-functions/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md), for the exponential majorant in the variable $t$ on compact discs: along a real-rooted subsequence $a_{nk}\le (e^x-1)^k$.
- [Entire functions](../../../../Analysis/complex-analysis/entire-functions/growth-of-entire-functions-along-continua/entire.md), for the contradiction in (1)–(3), v1 p. 3. Infinitely many real-rooted outputs would yield an entire limit. The Eulerian exponential generating function in (2)–(3), recalled there from Stanley, gives $(1-t)/(1-t\exp(x-tx))$, which has a pole.

## Expansion

Formalize Proposition 2.1 with $x$ fixed before the bound $N$ is chosen. The contradiction excludes an infinite subsequence of real-rooted outputs; it is not just one numerical counterexample.

## Related results

- [The coefficient log-concavity transform](https://github.com/facebookresearch/atlas-lean/blob/547073692a1ec6053a24eb9d87c51616e39e1ecb/graph/roadmap/Algebra/zeros-of-polynomials/real-rooted-polynomials/coefficient-log-concavity-transform/README.md), a different operation on coefficients.
- [Real roots under the Bell and Hermite polynomial transforms](https://github.com/facebookresearch/atlas-lean/blob/adedac895d96a82bda990b557715f92ac90f814c/graph/roadmap/Algebra/zeros-of-polynomials/real-rooted-polynomials/real-roots-under-bell-and-hermite-polynomial-transforms.md), linear transforms with different images of the monomials.

## Sources

- Petter Brändén and Katharina Jochemko, [*The Eulerian transformation*](https://doi.org/10.1090/tran/8539), *Transactions of the American Mathematical Society* **375** (2022), no. 3, 1917–1931. Locators refer to [arXiv:2103.00890v1](https://arxiv.org/abs/2103.00890v1): definition of the transform and weak-excedance convention, p. 1; §2, (1)–(3) and Proposition 2.1, p. 3. The conjecture refuted by the proposition is attributed there to Brenti.
