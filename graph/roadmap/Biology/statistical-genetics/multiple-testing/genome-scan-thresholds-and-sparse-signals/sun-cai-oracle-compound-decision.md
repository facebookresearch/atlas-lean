# Sun-Cai oracle compound decision rule for FDR control

In the two-groups model without ties in the local false discovery rate, thresholding it is the optimal rule for controlling the marginal false discovery rate, and a consistent plug-in version is asymptotically valid and optimal.

Let $z_1,\dots,z_m$ be independent with density $f=\pi_0f_0+(1-\pi_0)f_1$, $\pi_0\in(0,1)$, let $\mathrm{Lfdr}(z)=\pi_0f_0(z)/f(z)$ (with $f>0$), assume $L=\mathrm{Lfdr}(z_1)$ has a continuous distribution with essential infimum $\ell_0$, let $\alpha\in(\ell_0,\pi_0)$, and define $\mathrm{mFDR}=\mathbb{E}V/\mathbb{E}R$ and $\mathrm{mFNR}=\mathbb{E}T/\mathbb{E}(m-R)$ for $V$ false rejections, $R$ rejections and $T$ false non-rejections.

**Theorem (Sun and Cai, 2007).** Under the hypotheses above, among decision rules with $\mathrm{mFDR}\le\alpha$, the rule rejecting when

$$
\mathrm{Lfdr}(z_i)\le\lambda_\alpha
$$

with $\lambda_\alpha$ any solution of $\mathbb{E}[L\mathbb{1}\{L\le\lambda\}]/\Pr(L\le\lambda)=\alpha$, minimizes the mFNR. The left side is continuous and nondecreasing from $\ell_0$ to $\pi_0$, so a solution exists; all solutions give almost surely the same rejection set (the smallest, $\lambda_\alpha=\inf$ of the solution set, is taken by convention). For $\alpha\le\ell_0$ no rule with positive expected rejections is feasible, and for $\alpha\ge\pi_0$ rejecting everything is feasible, with mFNR defined as $0$ when $\mathbb{E}(m-R)=0$. If $\hat\pi_0\to\pi_0$ and $\widehat{\mathrm{Lfdr}}\to\mathrm{Lfdr}$ uniformly in probability, the adaptive procedure rejecting the largest set of smallest $\widehat{\mathrm{Lfdr}}$ values whose running mean is at most $\alpha$ has mFDR $\alpha+o(1)$ and mFNR within $o(1)$ of the oracle.

## Depends on

None.

## Proof depends on

- [Local fdr is the posterior null probability](../../../../Probability/hypothesis-testing/two-groups-model-and-local-false-discovery-rates/cond-exp-null-eq-local-fdr.md)
- [Two-groups model](../../../../Probability/hypothesis-testing/two-groups-model-and-local-false-discovery-rates/two-groups-model.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Compound decision formulation of multiple testing.
2. Optimality of Lfdr thresholding for mFDR.
3. Adaptive data-driven procedure and its asymptotics.

## Sources

- [W. Sun and T. T. Cai, *Oracle and adaptive compound decision rules for false discovery rate control*, Journal of the American Statistical Association 102 (2007), 901-912](https://doi.org/10.1198/016214507000000545)
