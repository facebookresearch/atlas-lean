# The Cauchy index from endpoint signs of a Sturm chain

Let $R$ be a real closed ordered field, let $a,b\in R$ satisfy $a<b$, and take $P,Q\in R[X]$ with $P\ne0$ and $\deg Q<\deg P$ (using $\deg 0=-\infty$). Start the sequence with $S_0=P$. If $Q\ne0$, put $S_1=Q$ and take each subsequent entry to be the negative of the remainder on dividing the preceding two: $S_{i+1}=-\operatorname{rem}(S_{i-1},S_i)$. Stop before the first zero remainder, so $S_s$ is the last nonzero entry. If $Q=0$, use the one-entry sequence $(P)$.

For a nonzero rational function $F$ and a point $x\in R$, write $F=(X-x)^m u$ with $m\in\mathbb Z$ and $u$ regular and nonzero at $x$. Put $e=\operatorname{sign}(u(x))$. Define $\sigma(F,x)=e$ if $m=0$, and $\sigma(F,x)=0$ otherwise. Thus a common factor at $x$ is cancelled before taking the sign; at a pole the sign is zero.

The right and left half-indices $I_x^+(F),I_x^-(F)$ are both zero unless $m<0$. At a pole they are $e/2$ and $(-1)^m e/2$, respectively. For $F=0$ set its sign and both half-indices to zero. The interval index uses the inward side at each endpoint:

$$
\operatorname{Ind}_a^b(F)=I_a^+(F)+\sum_{a<x<b}\bigl(I_x^+(F)-I_x^-(F)\bigr)-I_b^-(F).
$$

Only poles contribute to this sum. Perrucci and Roy's endpoint formula is

$$
\operatorname{Ind}_a^b(Q/P)=\frac12\sum_{i=0}^{s-1}\left(\sigma(S_{i+1}/S_i,b)-\sigma(S_{i+1}/S_i,a)\right).
$$

Neither endpoint is required to avoid the common roots of $P$ and $Q$. For $Q=0$ the sum is empty and the index is zero.

## Depends on

- [An ordered field](../../../SetTheory/number-systems/order-completeness-of-the-real-line/ordered-field.md), for the compatible field order.
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), here over the real closed field $R$.
- [Degree gives Euclidean division over a field](../../polynomials/univariate-polynomial-arithmetic/euclidean-division-over-a-field.md), for polynomial division with remainder.
- [The signed remainder sequence of two polynomials](signed-remainder-sequences/two-input-signed-remainders.md), for the terminating chain with the two specified inputs.
- Perrucci–Roy, Definitions 1, 2 and 5 (v2, pp. 2–4), for the one-sided indices, their interval sum and the sign after cancellation; only roots of the nonzero denominator contribute, so the interval sum has finite support (see [A polynomial over an integral domain has at most as many roots as its degree](../card-roots-le-degree.md)).

## Proof depends on

- Perrucci–Roy, Lemmas 24–25 and Proposition 26 (v2, pp. 13–14): scaling, invariance under removal of the polynomial part, and inversion supply the index identities used for the chain.
- Definition 27 and Corollary 31 (v2, pp. 14–16): for $Q\ne0$, the two signs in each signed-remainder recurrence are positive in the special-chain convention, and the final entry divides its predecessor. These are the hypotheses used in the proof of Theorem 6 on p. 16.

## Expansion

Formalize Theorem 6 with the half-indices at $a,b$ and the signs of the rational quotients, including at removable singularities.

## Sources

- Daniel Perrucci and Marie-Françoise Roy, [*A new general formula for the Cauchy index on an interval with subresultants*](https://doi.org/10.1016/j.jsc.2020.07.016), *Journal of Symbolic Computation* **109** (2022), 465–481. Locators for [arXiv:1812.02470v2](https://arxiv.org/pdf/1812.02470v2): Definitions 1–2, pp. 2–3; Definitions 3 and 5, p. 4; Theorem 6, p. 5; proof via Corollary 31, p. 16.
