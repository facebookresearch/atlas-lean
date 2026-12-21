# Invertible factors lie in the future tail

Let $T:X\to X$ and $S:Y\to Y$ be measurable maps preserving the probabilities of $(X,\mathcal B,\mu)$ and $(Y,\mathcal F,\nu)$, respectively. Suppose $S$ has a measurable, measure-preserving inverse $R:Y\to Y$ modulo null sets: $RS=SR=\mathrm{id}_Y$ almost everywhere for $\nu$. Let $\pi:X\to Y$ be a factor map, meaning that it is measurable, $\pi_*\mu=\nu$ and $\pi T=S\pi$ almost everywhere for $\mu$.

Write $U$ for pullback by $T$ on events modulo null sets. For every $B\in\mathcal F$ and every integer $n\ge 0$,

$$
[\pi^{-1}B]=U^n[\pi^{-1}((R^n)^{-1}B)].
$$

The pulled-back event algebra lies in the future tail $\mathfrak D_T$. If $T$ is **exact**, meaning that $\mathfrak D_T$ consists only of the null and conull classes, every event of the target has probability zero or one. This conclusion concerns event classes, not the existence of a pointwise quotient.

## Expansion

- The pullback identity for target events at every time $n$.
- Inclusion of the factor algebra in the future tail.
- Triviality modulo null sets of every invertible factor of an exact system.

## Depends on

- [The future tail](invertible-observations-and-the-future-tail.md)
- [Measure-preserving maps](../ergodic-theorems-and-averages/measure-preserving-transformations/transporting-a-measure-exactly.md)
- [Inverse maps and intertwining modulo null sets](../kolmogorov-sinai-entropy/is-isomorphic-mod0.md)

## Proof depends on

- [Iteration of almost-everywhere semiconjugacy](../kolmogorov-sinai-entropy/iterate-comp-ae-eq.md)
- [Maximality of the invertible subalgebra](largest-invertible-subalgebra.md)

## Sources

The inclusion in the future tail and the obstruction for exact systems are derived here. The proof is in the commit message.
