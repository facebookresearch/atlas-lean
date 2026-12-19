# Agile mirror descent regret and exponentiated gradient

The remaining questions concern the regret of the agile update and exponentiated gradient on the
simplex of $n$ probabilities. In the latter case use the negative entropy $R(x)=\sum_i x_i\log x_i$
with $0\log 0=0$. Write $g_t$ for the loss gradient at the decision in round $t$ of $T$ and
$\|g_t\|_\infty=\max_i |g_t(i)|$.

## Expansion

- Find a verified local-norm regret bound for agile online mirror descent, stated for runs in which the chosen subgradients and the dual updates exist, checking the constants and the order of the Bregman arguments in the proof of Theorem 5.6.
- Identify the projections of both entropy updates with the normalized exponential update of Algorithm 15, treating zero comparator coordinates separately from positive iterates.
- State Corollary 5.7 for $T\ge 1$, $n\ge 2$ and $G_\infty>0$: for $\|g_t\|_\infty\le G_\infty$ and $\eta=\sqrt{\log n/(2T G_\infty^2)}$, the target regret bound is $2G_\infty\sqrt{2T\log n}$.

## Depends on

- [Online convex optimization protocol and projected online gradient descent](../online-convex-optimization-algorithms/online-convex-optimization-and-projected-ogd.md)
- [Lazy and agile online mirror descent](lazy-and-agile-online-mirror-descent.md)
- [Regularizer and relative diameter in online convex optimization](regularizer-and-relative-diameter.md)
- [Local norms for consecutive decisions](local-norms-for-consecutive-decisions.md)
- [Bregman divergence (prox-function) of a distance-generating function](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman.md)
- [Standard simplex](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/simplex.md)
- [The entropy distance-generating function](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/entropy.md)
- [The uniform point of the simplex](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/uniform.md)
- [The relative interior of the simplex](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/pos-simplex.md)
- [Gradient of a function on Euclidean coordinate space](../../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)

## Proof depends on

- [Three-point identity for Bregman divergences](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman-three-point.md)
- [Regret of regularized follow-the-leader in local norms](rftl-regret-in-local-norms.md)
- [Lazy online mirror descent and RFTL give the same linear-loss predictions](lazy-mirror-descent-and-rftl-for-linear-losses.md)
- [The prox step of the entropy is the multiplicative-weights update](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/entropy-prox-multiplicative.md)
- [The $\omega$-diameter of the simplex under the entropy is at most $\log n$](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman-entropy-uniform-le.md)

## Background

- [Regret of entropic mirror descent for prediction with expert advice](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/multiplicative-weights-regret-le.md)

## Sources

- E. Hazan, *Introduction to Online Convex Optimization*, second edition, [author’s text, arXiv:1909.05207v3 (2023)](https://arxiv.org/pdf/1909.05207v3), §5.3.2, Theorem 5.6 and its proof, pp. 79–81, and §5.4.2, pp. 82–83, Algorithm 15 and Corollary 5.7.
