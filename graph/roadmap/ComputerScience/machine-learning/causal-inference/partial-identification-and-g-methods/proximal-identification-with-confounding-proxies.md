# Proximal identification of causal effects with treatment and outcome confounding proxies

With an unmeasured confounder, a treatment-side proxy and an outcome-side proxy satisfying conditional independence and stratum-wise completeness conditions identify the mean potential outcome through an outcome confounding bridge function.

**Theorem (proximal identification).** Let $A$ be a treatment, $Y$ an outcome, $X$ measured covariates, $U$ an unmeasured confounder, and $Z,W$ proxies, with potential outcomes $Y^a$ satisfying consistency $Y=Y^A$ and latent ignorability $Y^a\perp\!\!\!\perp A\mid(U,X)$, and with $\mathbb E|Y^a|<\infty$. Assume $Z\perp\!\!\!\perp(Y,W)\mid(A,U,X)$ and $W\perp\!\!\!\perp(A,Z)\mid(U,X)$, and positivity $0<P(A=a\mid U,X)$ almost surely. Assume completeness at each covariate stratum: for almost every $x$ and every $g$ with $\mathbb E[g(U)^2\mid X=x]<\infty$,

$$
\mathbb E[g(U)\mid Z,A=a,X=x]=0\ \text{almost surely}\ \Longrightarrow\ g(U)=0\ \text{almost surely given }X=x .
$$

If there exists $h$ with $\mathbb E[h(W,a,X)^2]<\infty$ solving

$$
\mathbb E[Y\mid Z,A=a,X]=\mathbb E[h(W,a,X)\mid Z,A=a,X]\quad\text{almost surely},
$$

and, for almost every $x$, the residual function $g_x(U)=\mathbb E[Y^a-h(W,a,X)\mid U,X=x]$ satisfies $\mathbb E[g_x(U)^2\mid X=x]<\infty$, so that it lies in the completeness class, then $\mathbb E[Y^a]=\mathbb E[h(W,a,X)]$, a functional of the observed law of $(Y,A,X,Z,W)$. Completeness only for functions of $U$ pooled across strata is not enough: a covariate-dependent confounder can satisfy pooled completeness while the identity fails.

## Expansion

Writing both sides of the bridge equation as conditional expectations over $U$ given $(Z,A=a,X=x)$ using the two proxy independences, stratum-wise completeness applied to $g_x(U)=\mathbb E[Y^a-h(W,a,x)\mid U,X=x]=\mathbb E[Y-h(W,a,x)\mid U,A=a,X=x]$, which is square integrable by assumption, gives $\mathbb E[Y\mid U,A=a,X]=\mathbb E[h(W,a,X)\mid U,X]$ almost surely; latent ignorability then gives $\mathbb E[Y^a\mid U,X]=\mathbb E[h(W,a,X)\mid U,X]$, and averaging over $(U,X)$ yields the identity. A good expansion adds pages for completeness of conditional laws at fixed covariates, the outcome bridge function and its integral equation, and the averaging step.

## Depends on

- [The back-door adjustment](../../probabilistic-graphical-models/causal-bayesian-networks/backdoor-adjustment.md)
- [Identification of the average treatment effect by inverse probability weighting](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/integral-ipw-ate.md)
- [Double robustness of the AIPW score for the average treatment effect](../../../../Probability/causal-inference/augmented-inverse-probability-weighting/augmented-inverse-probability-weighting-with-mis/integral-aipw-atescore.md)

## Proof depends on

- [The back-door adjustment](../../probabilistic-graphical-models/causal-bayesian-networks/backdoor-adjustment.md)
- [Identification of the average treatment effect by inverse probability weighting](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/integral-ipw-ate.md)

## Sources

- W. Miao, Z. Geng, E. J. Tchetgen Tchetgen, *Identifying causal effects with proxy variables of an unmeasured confounder*, Biometrika 105(4):987-993, 2018. Section 3, completeness conditions (ii)-(iii) and the integral equation (6). <https://doi.org/10.1093/biomet/asy038>
- E. J. Tchetgen Tchetgen, A. Ying, Y. Cui, X. Shi, W. Miao, *An introduction to proximal causal inference*, Statistical Science 39(3):375-390, 2024. Section 3 (proximal identification). <https://doi.org/10.1214/23-STS911>
