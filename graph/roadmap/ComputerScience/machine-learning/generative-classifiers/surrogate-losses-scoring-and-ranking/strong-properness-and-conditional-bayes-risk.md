# Strong properness and strong concavity of the conditional Bayes risk

Let $\lambda>0$ and let $c:\{-1,1\}\times[0,1]\to[0,\infty]$ be a regular
proper loss. Thus $L_c(u,u)=H_c(u)$ for every $u\in[0,1]$, and only $c(1,0)$
and $c(-1,1)$ may be infinite. Here $L_c$ and $H_c$ are the conditional risk
and conditional Bayes risk.

Then $c$ is $\lambda$-strongly proper if and only if $H_c$ is $\lambda$-strongly
concave on $[0,1]$: for all $u,v\in[0,1]$ and $0<t<1$,

$$
H_c(tu+(1-t)v)\ \ge\ t H_c(u)+(1-t)H_c(v)
                       +\frac{\lambda}{2}t(1-t)(u-v)^2.
$$

## Depends on

- [Strong properness of a binary loss](strong-properness-of-a-binary-loss.md)
- [Is Proper](../../../../GameTheory/mechanism-design/proper-scoring-rules/is-proper.md), for the score $-c$.
- [Is Regular](../../../../GameTheory/mechanism-design/proper-scoring-rules/is-regular.md), for the same score.

## Proof depends on

- [Characterization of proper scoring rules](../../../../GameTheory/mechanism-design/characterization-of-proper-scoring-rules.md), for the generalized subgradient representation in the reverse implication.

## Sources

- S. Agarwal, [*Surrogate Regret Bounds for Bipartite Ranking via Strongly Proper Losses*](https://jmlr.org/papers/volume15/agarwal14b/agarwal14b.pdf), Journal of Machine Learning Research 15 (2014), §2.3.1, p. 1657, (13), regularity and Theorem 3; §4, Lemmas 8–9 and Theorem 10, p. 1662.
