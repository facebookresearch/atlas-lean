# Sharp risk differences without full overlap

Fix a finite observed probability table for a pre-treatment stratum, a binary assignment and a binary outcome. Under consistency and within-stratum exchangeability, the table determines an interval of possible population risk differences. Its width is exactly the population mass lacking one arm.

Let $p$ on $S\times\{0,1\}^2$ and $K_t,M_t,a_{xt},w_x$ be as in the [supported risk sum and missing arm mass](supported-risk-sum-and-missing-arm-mass.md). Range over **all probability laws** $Q$ of $(X,T,Y(0),Y(1))$ on $S\times\{0,1\}^3$ such that:

1. $(X,T,Y(T))$ has law $p$ (consistency with the observed table);
2. for each $t\in\{0,1\}$, $Y(t)$ and $T$ are conditionally independent given $X$. Impose no restriction relating the two potential outcomes beyond these conditions and their binary range.

No overlap hypothesis is imposed. The set of all $E_Q[Y(1)-Y(0)]$ is the **closed interval**

$$
[\,K_1-K_0-M_0,\quad K_1+M_1-K_0\,].
$$

In particular the risk difference is point identified exactly when both arms occur in every positive-mass stratum. This is a population-law statement, not a confidence interval or a claim that a sample with an empty cell establishes lack of overlap.

## Proof

On a positive-mass stratum let $r_t(x)=Q(Y(t)=1\mid X=x)$. If $a_{xt}>0$, conditional exchangeability and consistency force $r_t(x)=p_{xt1}/a_{xt}$. If $a_{xt}=0$, only $0\le r_t(x)\le1$ is forced. Summing with weights $w_x$ bounds each arm mean between $K_t$ and $K_t+M_t$; subtract the upper control bound for the lower contrast and the lower control bound for the upper contrast.

To see that **every value** is possible, fix $0\le\lambda\le1$. Keep all supported risks fixed. For an unsupported treated cell set $r_1(x)=\lambda$; for an unsupported control cell set $r_0(x)=1-\lambda$. Draw $X$ with weights $w_x$. Given any $x$ of positive weight, draw $T$ with success probability $a_{x1}/w_x$, and independently draw two Bernoulli potential outcomes with the prescribed arm risks, independently of each other. At zero-weight strata choose arbitrary conditional laws. This construction even gives joint conditional exchangeability. The resulting observed success mass is $a_{xt}r_t(x)=p_{xt1}$ on supported cells and zero elsewhere; the failure mass is $a_{xt}-p_{xt1}$. The contrast is the lower endpoint plus $\lambda(M_0+M_1)$. This proves attainability, including when the width is zero. Because a positive-weight stratum cannot lack both arms, the width counts each stratum missing an arm exactly once.

## Boundary check

In the reminder example, with both arms in both groups, $(K_1,M_1)=(0.55,0)$ and $(K_0,M_0)=(0.45,0)$, giving the singleton $\{0.10\}$. When the second group, half the population, can receive no reminder, the corresponding pairs are $(0.15,0.50)$ and $(0.45,0)$. The whole interval $[-0.30,0.20]$ is attainable; dropping that group changes the estimand. Without exchangeability even the supported risks need not equal the corresponding counterfactual means, as in the distinct [no-assumption treatment bounds](../../nonparametric-survival/potential-outcomes-and-causal-identification/manski-treatment-bounds/bounds-sound.md).

## Depends on

- [Supported risk sum and missing arm mass](supported-risk-sum-and-missing-arm-mass.md)
- [Observed outcome from potential outcomes](../../nonparametric-survival/potential-outcomes-and-causal-identification/observed.md)
- [Conditional independence given a discrete variable](../../nonparametric-survival/potential-outcomes-and-causal-identification/cond-indep-discrete.md)

## Proof depends on

- [Supported risk sum and missing arm mass](supported-risk-sum-and-missing-arm-mass.md)
- [Observed outcome from potential outcomes](../../nonparametric-survival/potential-outcomes-and-causal-identification/observed.md)
- [Conditional independence given a discrete variable](../../nonparametric-survival/potential-outcomes-and-causal-identification/cond-indep-discrete.md)
- [Decomposition of an integral over the fibers of a finite covariate](integral-eq-sum-preimage.md)

## Sources

- Khan, Saveski and Ugander, [*Off-policy Evaluation Beyond Overlap*](https://proceedings.mlr.press/v235/khan24b.html), ICML 2024, §§3–4, equation (1), equation (2) and the bounded-response extrema immediately following. Apply their supported/unsupported split separately to each fixed assignment, with response bounds zero and one. The joint construction above explains why the arm extrema can be combined and interpolated for this binary finite-table contrast; no Lipschitz assumption is used.
- Ding, [*A First Course in Causal Inference*, public lecture notes](https://arxiv.org/pdf/2305.18793v1), Chapter 10, Theorem 10.1 (identification under ignorability), the overlap discussion after Theorem 11.2, and §18.2 (subtracting arm bounds for an average effect). The latter section alone does not impose exchangeability or give these tighter bounds.
