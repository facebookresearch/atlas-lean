# Threshold dynamics of the k-stage malaria model

This page is about a within-host malaria model with healthy red blood cells, $k$ age classes of parasitized cells and free merozoites. It asks when the parasite is cleared and when it settles at an endemic equilibrium. The answer is given in terms of a basic reproduction number $\mathcal R_0$, with or without a gametocyte compartment.

**Model.** Let $x$ be healthy red blood cells (RBC), $y_1,\dots,y_k$ parasitized RBC in successive age classes, and $m$ free merozoites:

$$
\begin{aligned}
\dot x &= \varphi(x) - \beta xm,\\
\dot y_1 &= \beta xm - \alpha_1y_1,\qquad \dot y_j = \gamma_{j-1}y_{j-1} - \alpha_jy_j\quad (j=2,\dots,k),\\
\dot m &= r\gamma_ky_k - \mu_mm - u\beta xm.
\end{aligned}
$$

All rates are positive. When $\alpha_j$ is $\gamma_j$ plus a stage mortality, $\gamma_j/\alpha_j$ is the probability of passing stage $j$. But the theorem needs no assumption such as $\alpha_j>\gamma_j$, because its only hypothesis is positivity of the parameters.

The parameters mean the following:

- $\beta$ is the contact (invasion) rate between RBC and merozoites.
- $\alpha_j$ is the exit rate of stage $j$, and $\gamma_j$ is the rate of passage from stage $j$ to stage $j+1$. For $j=k$, $\gamma_k$ is the rate of bursting.
- $\mu_m$ is the death rate of free merozoites.
- $r$ is the number of merozoites per bursting cell.
- $u\ge 0$ is the mean number of merozoites lost per invasion.

The RBC dynamics is $\varphi(x)=f(x)-\mu_xx$. Here $f(x)$ is the production of RBC by the bone marrow and $\mu_x$ is the RBC death rate. $\varphi$ is $C^1$ with a unique $x^*>0$ such that $\varphi>0$ on $[0,x^*)$ and $\varphi<0$ on $(x^*,\infty)$ (homeostatic RBC production), and $\varphi'$ is its derivative. Define

$$
\mathcal R_0 = \frac{r\beta x^*}{\mu_m+u\beta x^*}\,\frac{\gamma_1\cdots\gamma_k}{\alpha_1\cdots\alpha_k}.
$$

The $x$-axis is the set of states with $y_1=\dots=y_k=m=0$. The positive orthant is the set of states with all components positive.

In item 3, $y_{k+1}$ is the concentration of gametocytes. $\rho>0$ is the factor of gametocyte production from bursting cells of stage $k$, and $\alpha_{k+1}>0$ is the gametocyte removal rate. The state space is then $\mathbb R_+^{k+3}$, and the disease-free equilibrium is $(x^*,0,\dots,0)$ in that space.

**Theorem.**

1. The disease-free equilibrium $(x^*,0,\dots,0)$ is globally asymptotically stable on $\mathbb R_+^{k+2}$ if and only if $\mathcal R_0\le 1$.
2. If $\mathcal R_0>1$, the disease-free equilibrium is unstable and there is a unique endemic equilibrium in the positive orthant, with

$$
\bar x = \frac{\mu_m}{\beta\Big[r\frac{\gamma_1\cdots\gamma_k}{\alpha_1\cdots\alpha_k}-u\Big]}.
$$

With $\alpha^* := -\max_{x\in[0,x^*]}\varphi'(x)$, if $u\beta\varphi(\bar x)\le\alpha^*\mu_m$ then the endemic equilibrium is globally asymptotically stable on the nonnegative orthant minus the $x$-axis.
3. The same holds when a gametocyte compartment $\dot y_{k+1}=\rho\gamma_ky_k-\alpha_{k+1}y_{k+1}$ is added, since it does not feed back.

## Expansion

Writing $z=(y_1,\dots,y_k,m)$, the parasite dynamics is $\dot z=\beta x\,z_{k+1}e_1 + A_0z - u\beta x\,z_{k+1}e_{k+1}$ with a stable Metzler matrix $A_0$. Here $\mathcal R_0$ is the spectral radius of the next-generation operator. It is the product of the merozoite yield $r\prod\gamma_j/\alpha_j$ and the fraction $\beta x^*/(\mu_m+u\beta x^*)$ of merozoites that invade before dying.

For $\mathcal R_0\le1$, the linear Lyapunov function $\beta x^*\langle e_{k+1},(-A_0)^{-1}z\rangle$ plus the Volterra term $x-x^*\ln x$ has a nonpositive derivative.

For $\mathcal R_0>1$, a Volterra-type function $a(x-\bar x\ln x)+\sum_i b_i(z_i-\bar z_i\ln z_i)$ works, with weights built from $A_0$. It works under the condition $u\beta\varphi(\bar x)\le\alpha^*\mu_m$. This condition holds automatically when $u=0$, and published malaria parameter values satisfy it.

## Sources

- A. Iggidr, J.-C. Kamgang, G. Sallet, J.-J. Tewa, *Global analysis of new malaria intrahost models with a competitive exclusion principle*, arXiv:1101.0922 (2011). <https://doi.org/10.48550/arXiv.1101.0922> — Theorem 2.1. Published version: SIAM Journal on Applied Mathematics 67(1) (2006), 260–278, <https://doi.org/10.1137/050643271>; the locator refers to the arXiv version.
