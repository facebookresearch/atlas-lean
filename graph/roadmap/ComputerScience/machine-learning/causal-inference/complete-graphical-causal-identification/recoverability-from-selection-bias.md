# Recoverability from selection bias in causal graphs

A conditional distribution can be recovered from data selected through a mechanism encoded in a causal graph, with no outside information, exactly when the outcome is d-separated from the selection indicator given the conditioning variables.

**Theorem (recoverability from selection bias).** Let $G$ be a DAG over $V\cup\{S\}$ with $S$ a binary selection indicator that has no children, let every variable in $V$ have at least two values, and suppose data are available only from $P(v\mid S=1)$, assumed strictly positive. For disjoint $X,Y\subseteq V$, the distribution $P(y\mid x)$ is s-recoverable, i.e. equal to a functional of $P(v\mid S=1)$ for every model compatible with $G$, if and only if

$$
(Y\perp\!\!\!\perp S\mid X)_{G},
$$

the d-separation of $Y$ from $S$ by $X$ in $G$, in which case $P(y\mid x)=P(y\mid x,S=1)$. If in addition unbiased samples of some covariates $T$ are available, $P(y\mid x)$ is recoverable when $Y\perp\!\!\!\perp S\mid X\cup T$ holds by d-separation and $P(t\mid x)$ is available, through $P(y\mid x)=\sum_tP(y\mid x,t,S=1)P(t\mid x)$.

## Expansion

Sufficiency is immediate from d-separation and the global Markov property. Necessity: if $Y$ and $S$ are d-connected given $X$, one constructs two models agreeing on $P(v\mid S=1)$ but with different $P(y\mid x)$ by tuning the selection mechanism along a d-connecting path. A good expansion adds pages for s-recoverability, the two-model construction and the extension with external covariate data.

## Depends on

- [d-separation](../../probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)
- [Selection bias](../../../../Probability/causal-inference/selection-bias/selection-bias.md)
- [The back-door adjustment](../../probabilistic-graphical-models/causal-bayesian-networks/backdoor-adjustment.md)

## Proof depends on

- [d-separation](../../probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)
- [The global Markov property](../../probabilistic-graphical-models/bayesian-networks/cond-indep-of-d-separated.md)

## Sources

- E. Bareinboim, J. Tian, J. Pearl, *Recovering from selection bias in causal and statistical inference*, Proceedings of the AAAI Conference on Artificial Intelligence 28(1), 2014. Theorem 1 and Section 4. <https://doi.org/10.1609/aaai.v28i1.9074>
