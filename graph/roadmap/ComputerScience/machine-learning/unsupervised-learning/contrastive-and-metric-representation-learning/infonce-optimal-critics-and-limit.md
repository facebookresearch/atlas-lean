# Optimal InfoNCE critics and the large-batch limit

For the [InfoNCE objective](infonce-objective.md), consider the supremum over measurable real
critics with integrable log ratios. Write $P$ for the joint law, $Q=P_X\otimes P_Y$ for the product
of its marginals, and $r=dP/dQ$, assuming $P\ll Q$. The questions concern attainment for fixed
batch size $K\ge 1$ and convergence to mutual information in nats as $K$ grows.

## Bounds

- [InfoNCE lower bound on mutual information](infonce-information-bound.md)
- [Logarithmic ceiling for InfoNCE](infonce-log-ceiling.md)

## Expansion

- Separate the case $K=1$ and determine which critics maximise the objective there.
- For $K\ge 2$ and $0<r<\infty$ almost everywhere under $Q$, settle optimality of $\log r(x,y)+c(x)$ for arbitrary measurable real $c$, with $x$ held fixed across candidates.
- If $K\ge 2$ and $Q\{r=0\}>0$, settle nonattainment for real critics, approximation by truncation and attainment when a score of $-\infty$ is allowed.
- For $0<r<\infty$ almost everywhere under $Q$ and $\log r$ integrable under $P$, settle convergence of the expected objective at the log density ratio to $D_{\mathrm{KL}}(P\,\|\,Q)$ as $K\to\infty$.

## Depends on

- [InfoNCE objective](infonce-objective.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Mutual information of a joint probability measure](../../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

None.

## Sources

- B. Poole, S. Ozair, A. van den Oord, A. A. Alemi and G. Tucker, [*On Variational Bounds of Mutual Information*](https://proceedings.mlr.press/v97/poole19a/poole19a.pdf), ICML 2019, PMLR 97, §2.3, p. 5174, equation (10) for the objective. The critic discussed just below (10) includes an additive term $c(y)$, and §2.5, p. 5175, equation (12), holds $y$ fixed rather than $x$. These passages provide context, not a proof of the expansion targets.
