# One holding interval with a time window

On a countable discrete state space take a jump–hold realization with arbitrary initial law and nonnegative off-diagonal rates $q(x,y)$ of finite row sums. Write $Y_n$ for the jump chain, $T_n$ for the arrival times starting at $T_0=0$, and $B$ for a set of ordered pairs of distinct states. Put $q_B(x)=\sum_{y:(x,y)\in B}q(x,y)$.

Fix $n\ge0$ and a deterministic Borel set $J\subseteq[0,\infty)$. Given the chain through $Y_n$ and the first $n$ unit clocks (those with indices below $n$), put $x=Y_n$, $u=T_n$ and let $h$ be the holding rate at $x$. The conditional probability that $T_{n+1}\in J$ and $(Y_n,Y_{n+1})\in B$ equals

$$
q_B(x)\int_{J\cap[u,\infty)}e^{-h(s-u)}\,ds.
$$

This is also the conditional expectation of $q_B(x)$ times the length of $J\cap[T_n,T_{n+1})$, with the rate inside the expectation. This product is bounded by the current unit clock. At an absorbing state the holding rate is one but both quantities are zero.

## Depends on

- [Is Jump Hold](is-jump-hold.md)
- [Jump Prob](jump-prob.md)
- [Jump Time](jump-time.md)
- [Hold Rate](hold-rate.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Conditional expectation given a σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Total rate](total-rate.md)

## Proof depends on

- [Integrals against the exponential law](../../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-exp-measure-eq-set-integral.md): apply to indicators.
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Expansion

First condition on a positive-probability state prefix. Use independence of clocks and chain to integrate the current clock independently of the next state and of earlier clocks.

## Sources

Derived here. The ATLAS file `library/Domains/Biology/Biophysics/AntitheticIntegralFeedback.lean` uses a related prefix calculation in `prefixBalance` for a fixed cutoff.
