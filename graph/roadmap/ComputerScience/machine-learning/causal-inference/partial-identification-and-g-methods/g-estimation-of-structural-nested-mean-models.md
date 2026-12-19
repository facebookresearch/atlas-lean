# Robins: g-estimation of structural nested mean models

Structural nested mean models describe time-varying treatment effects through blip functions whose parameters are identified by g-estimation equations, even when confounders are affected by earlier treatment.

**Theorem (g-estimation).** Let $L_0,A_0,\dots,L_K,A_K,Y$ be as for marginal structural models, each $A_k$ taking values in a finite set $\mathcal A\ni0$ containing the reference level $0$, with consistency, sequential exchangeability for all regimes that follow the observed history up to $k$ and the reference level afterwards, and positivity $f(a_k\mid\bar a_{k-1},\bar l_k)>0$ for every $a_k\in\mathcal A$ (in particular $a_k=0$) wherever $f(\bar a_{k-1},\bar l_k)>0$. Assume $\mathbb E|Y^{\bar a}|<\infty$ for every history $\bar a$ and that the blips $\gamma_k(\bar L_k,\bar A_k;\psi)$ are integrable for the parameters considered. A structural nested mean model specifies, for $k=0,\dots,K$,

$$
\mathbb E\big[Y^{\bar A_{k},\underline 0_{k+1}}-Y^{\bar A_{k-1},\underline 0_{k}}\mid\bar L_k,\bar A_k\big]=\gamma_k(\bar L_k,\bar A_k;\psi^\ast),
$$

with known functions $\gamma_k$ vanishing when $A_k=0$, where $\underline 0_k$ sets treatment to $0$ from time $k$ on. Let $H(\psi)=Y-\sum_{k}\gamma_k(\bar L_k,\bar A_k;\psi)$. Then for all bounded measurable functions $d_k$,

$$
\mathbb E\Big[\sum_{k=0}^{K}d_k(\bar L_k,\bar A_{k-1})\big(A_k-\mathbb E[A_k\mid\bar L_k,\bar A_{k-1}]\big)H(\psi^\ast)\Big]=0,
$$

and if the $d_k$ make the resulting equation have a unique root, $\psi^\ast$ is identified as that root.

## Expansion

$H(\psi^\ast)$ mimics the potential outcome under no treatment from time $k$ on in conditional mean, so by sequential exchangeability its conditional mean given $(\bar L_k,\bar A_{k-1})$ does not depend on $A_k$; hence it is uncorrelated with any function of $A_k$ centered by its conditional mean. A good expansion adds pages for blip functions, the mean-independence property of $H(\psi^\ast)$, and the choice of $d_k$ for local identification and efficiency.

## Depends on

- [Sequential exchangeability and the g-formula](../../probabilistic-graphical-models/sequential-exchangeability-and-the-g-formula.md)
- [Identification of the average treatment effect by inverse probability weighting](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/integral-ipw-ate.md)

## Proof depends on

- [Sequential exchangeability and the g-formula](../../probabilistic-graphical-models/sequential-exchangeability-and-the-g-formula.md)
- [Inverse probability of treatment weighting identifies marginal structural models](iptw-identifies-marginal-structural-models.md)

## Sources

- J. M. Robins, *Correcting for non-compliance in randomized trials using structural nested mean models*, Communications in Statistics - Theory and Methods 23(8):2379-2412, 1994. Sections 2-3 (structural nested mean models and g-estimation). <https://doi.org/10.1080/03610929408831393>
