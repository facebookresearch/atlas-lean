# Gorban–Yablonsky Extended Detailed Balance for Irreversible Reactions

A mass-action system with both reversible and irreversible reactions is a limit of detailed-balanced reversible systems exactly when its reversible subnetwork obeys Wegscheider's conditions and no oriented cycle of irreversible reactions exists modulo reversible reactions.

Fix species $X_1,\dots,X_n$ and a finite reaction network $\mathcal{R}=\mathcal{R}_{\mathrm{rev}}\sqcup\mathcal{R}_{\mathrm{irr}}$ partitioned into reversible reaction pairs $\alpha_r\rightleftharpoons\beta_r$ ($r=1,\dots,m_{\mathrm{rev}}$) with forward and reverse rate constants $k_r^+,k_r^->0$, and irreversible reactions $\alpha_s\to\beta_s$ ($s=1,\dots,m_{\mathrm{irr}}$) with rate constants $k_s^+>0$, where $\alpha_j,\beta_j\in\mathbb{Z}_{\ge 0}^n$ and reaction vectors are $\gamma_j=\beta_j-\alpha_j\ne 0$. The mass-action ODE is

$$
\dot x=\sum_{r=1}^{m_{\mathrm{rev}}}\bigl(k_r^+x^{\alpha_r}-k_r^-x^{\beta_r}\bigr)\gamma_r+\sum_{s=1}^{m_{\mathrm{irr}}}k_s^+x^{\alpha_s}\gamma_s .
$$

A family of detailed-balanced reversible mass-action systems on $\mathcal{R}$ obtained by equipping each irreversible step $s\in\mathcal{R}_{\mathrm{irr}}$ with a reverse rate constant $k_s^-(\varepsilon)>0$ (and perturbing $(k_r^+(\varepsilon),k_r^-(\varepsilon),k_s^+(\varepsilon))\to(k_r^+,k_r^-,k_s^+)$ as $\varepsilon\downarrow 0$) is said to have the given system as its detailed-balanced limit if $k_s^-(\varepsilon)\to 0$ as $\varepsilon\downarrow 0$ for every $s\in\mathcal{R}_{\mathrm{irr}}$ and every system in the family admits a positive detailed-balanced equilibrium $c(\varepsilon)\in\mathbb{R}^n_{>0}$ satisfying $k_j^+(\varepsilon)c(\varepsilon)^{\alpha_j}=k_j^-(\varepsilon)c(\varepsilon)^{\beta_j}$ for all $j\in\mathcal{R}$.

**Theorem (Gorban–Yablonsky extended detailed balance).** The mass-action system $(\mathcal{R},k)$ is a detailed-balanced limit of reversible detailed-balanced systems if and only if both conditions hold:

1. (Reduced Wegscheider conditions.) The reversible subnetwork $\mathcal{R}_{\mathrm{rev}}$ admits a positive detailed-balanced equilibrium, equivalently $\prod_{r=1}^{m_{\mathrm{rev}}}(k_r^+/k_r^-)^{\lambda_r}=1$ for every vector $\lambda\in\mathbb{R}^{m_{\mathrm{rev}}}$ with $\sum_{r=1}^{m_{\mathrm{rev}}}\lambda_r\gamma_r=0$.
2. (No irreversible cycles modulo reversible reactions.) The convex hull $\operatorname{conv}\{\gamma_s:s\in\mathcal{R}_{\mathrm{irr}}\}$ is disjoint from the linear span $S_{\mathrm{rev}}=\operatorname{span}\{\gamma_r:r\in\mathcal{R}_{\mathrm{rev}}\}$; equivalently, there is no nonzero nonnegative vector $\mu\in\mathbb{R}^{m_{\mathrm{irr}}}_{\ge 0}\setminus\{0\}$ and vector $\lambda\in\mathbb{R}^{m_{\mathrm{rev}}}$ with $\sum_s\mu_s\gamma_s+\sum_r\lambda_r\gamma_r=0$.

When both conditions hold, there exists a vector $\eta\in\mathbb{R}^n$ with $\eta\cdot\gamma_r=0$ for all $r\in\mathcal{R}_{\mathrm{rev}}$ and $\eta\cdot\gamma_s>0$ for all $s\in\mathcal{R}_{\mathrm{irr}}$, and the linear function $-\eta\cdot x$ is nonincreasing along every trajectory of the system, since $\tfrac{d}{dt}(-\eta\cdot x)=-\sum_s k_s^+x^{\alpha_s}\,\eta\cdot\gamma_s\le 0$.

## Context

Realistic combustion, catalytic and atmospheric mechanisms routinely drop negligibly slow reverse steps to obtain irreversible reactions, which formally breaks classical detailed balance. Gorban and Yablonsky's theorem gives the exact algebraic and convex-geometric criterion ensuring that such irreversible idealizations remain thermodynamically consistent limits of microscopic reversibility.

## Depends on

None.

## Proof depends on

None.

## Expansion

Necessity of condition 1 follows by taking logarithms of the detailed-balance relations on $\mathcal{R}_{\mathrm{rev}}$ and passing to the limit $\varepsilon\downarrow 0$. For necessity of condition 2, taking logarithms of $k_j^+(\varepsilon)c(\varepsilon)^{\alpha_j}=k_j^-(\varepsilon)c(\varepsilon)^{\beta_j}$ along any linear combination $\sum_s\mu_s\gamma_s+\sum_r\lambda_r\gamma_r=0$ with $\mu\ge 0$, $\mu\ne 0$ gives $\sum_s\mu_s\ln(k_s^+(\varepsilon)/k_s^-(\varepsilon))+\sum_r\lambda_r\ln(k_r^+(\varepsilon)/k_r^-(\varepsilon))=0$, which is impossible because $\ln(k_s^+(\varepsilon)/k_s^-(\varepsilon))\to+\infty$ while the reversible terms stay bounded. Sufficiency applies Gordan's / Farkas's separation theorem to the compact convex hull $\operatorname{conv}\{\gamma_s\}$ and the subspace $S_{\mathrm{rev}}$ to construct $\eta\in S_{\mathrm{rev}}^\perp$ with $\eta\cdot\gamma_s>0$, and sets $c_i(\varepsilon)=c_i^0\exp(\eta_i/\varepsilon)$ with $c^0$ detailed balanced for $\mathcal{R}_{\mathrm{rev}}$, giving $k_s^-(\varepsilon)=k_s^+c(\varepsilon)^{-\gamma_s}\to 0$ exponentially. Prerequisites include the classical Wegscheider detailed-balance equivalence, hyperplane separation for compact convex sets and subspaces (Farkas–Gordan lemma).

## Sources

- [A. N. Gorban and G. S. Yablonsky, Extended detailed balance for systems with irreversible reactions, Chem. Eng. Sci. 66 (2011) 5388–5399](https://doi.org/10.1016/j.ces.2011.07.054)
