# Fisher–KPP closure for age-independent rates

This page concerns an age-structured model of motile, dividing cells. It asks when the total cell density obeys a closed equation of its own, without reference to the age distribution of the cells.

**Setting.** Let $u(a,x,t)$ be the density of motile cells of age $a$ (time since last division) at $x\in\mathbb R$, with total density $P=\int_0^\infty u\,da$. Cells age at unit rate, diffuse with coefficient $\kappa>0$, die at rate $\mu(a,P)\ge0$ and divide at rate $\beta(a,P)\ge0$, each division producing two newborn cells:

$$\partial_tu+\partial_au=\kappa\,\partial_x^2u-\big[\mu(a,P)+\beta(a,P)\big]u,\qquad u(0,x,t)=2\int_0^\infty\beta(a,P)\,u(a,x,t)\,da ,$$

with $u\to0$ as $a\to\infty$. Age-independent rates $\mu(P)$, $\beta(P)$ are continuous and non-negative functions of $P$ alone. For affine feedback, $\beta_0,\beta_1,\mu_0,\mu_1$ are real constants with $\beta(P)=\beta_0-\beta_1P$ and $\mu(P)=\mu_0+\mu_1P$, taken on the range of $P$ where both are non-negative. The Fisher–KPP equation with linear growth rate $r>0$ and carrying capacity $K>0$ is $\partial_tP=\kappa\,\partial_x^2P+rP(1-P/K)$.

**Lemma.** If $\mu(a,P)=\mu(P)$ and $\beta(a,P)=\beta(P)$, then $P$ solves $\partial_tP=\kappa\,\partial_x^2P+[\beta(P)-\mu(P)]P$; for affine feedback $\beta=\beta_0-\beta_1P$, $\mu=\mu_0+\mu_1P$ this reads $\partial_tP=\kappa\,\partial_x^2P+\big[(\beta_0-\mu_0)-(\beta_1+\mu_1)P\big]P$, and when $\beta_0>\mu_0$ and $\beta_1+\mu_1>0$ it is the Fisher–KPP equation with $r=\beta_0-\mu_0$ and $K=(\beta_0-\mu_0)/(\beta_1+\mu_1)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Stéphanie M. C. Abo, Ruth E. Baker, "Survival and invasion dynamics in cell populations: an analytical framework for threshold behaviour in nonlinear age-structured models", arXiv:2511.17279 (2025; numbering as in v2; an unrefereed preprint, no published version found), model (2.2)–(2.3), Lemma 2.1 (Section 2.1), <https://doi.org/10.48550/arXiv.2511.17279>.
