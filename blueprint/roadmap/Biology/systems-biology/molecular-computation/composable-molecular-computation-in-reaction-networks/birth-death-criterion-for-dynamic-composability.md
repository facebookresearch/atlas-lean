# Birth-death criterion for dynamic composability

This page concerns two composed molecular computers whose downstream layer has one output species and, once its inputs are absorbed into the rate constants, is a birth-death network, so its deficiency need not be zero. It asks when such layers can run in parallel and still reach the composite result.

**Setting.** A mass-action chemical reaction computer (msCRC) is a mass-action reaction network whose species are split into input species and output species. An msCRC $\mathscr{C}^1$, with input concentrations $x^1$ and output concentrations $y^1$, computes a value $\bar y^1$ as the limit of its output species $y^1$ under $\dot x^1 = f^1(x^1,y^1)$, $\dot y^1 = g^1(x^1,y^1)$. A second msCRC $\mathscr{C}^2$, with output concentrations $y^2$, reads $y^1$ as its input, $\dot y^2 = g^2(y^1, y^2)$, and computes $\bar y^2$ from the input value $\bar y^1$. Throughout, the layers are composable (the output species of $\mathscr{C}^1$ are the input species of $\mathscr{C}^2$, and no output species of $\mathscr{C}^2$ is an input species of $\mathscr{C}^1$) and satisfy two standing assumptions: (A.1) run separately, $\mathscr{C}^1$ follows $\dot x^1=f^1(x^1,y^1)$, $\dot y^1=g^1(x^1,y^1)$ from $(x^1_0,y^1_0)$, and $\mathscr{C}^2$ follows $\dot x^2=0$, $\dot y^2=g^2(x^2,y^2)$ from $x^2(0)=\bar y^1$, $y^2(0)=y^2_0$, where $x^2$ are the concentrations of its input species, so its input species act as catalysts; (A.2) along these separate runs $y^1(t)\to\bar y^1$ and $y^2(t)\to\bar y^2$. The coupled system is $\dot x^1=f^1(x^1,y^1)$, $\dot y^1=g^1(x^1,y^1)$, $\dot y^2=g^2(y^1,y^2)$ from $(x^1_0,y^1_0,y^2_0)$. The two layers are *dynamically composable* if, running all reactions in parallel as the coupled system,

$$\lim_{t\to\infty}\bigl(y^1(t), y^2(t)\bigr) = (\bar y^1, \bar y^2),$$

i.e. the downstream layer need not wait for the upstream layer to finish.

The reduced system of $\mathscr{C}^2$ is obtained by removing its input species and absorbing their concentrations $y^1(t)$ into the rate constants, so it has the dynamics of $y^2$. For a one-species downstream layer, with output species $Z$ of concentration $s=y^2$, this reduced system is a birth-death network if its reactions are productions $nZ\to(n+1)Z$ of order $n\ge0$ with coefficient $\kappa_n$ and degradations $nZ\to(n-1)Z$ of order $n\ge1$ with coefficient $\kappa_{-n}$, the coefficients possibly depending on $y^1(t)$. Then $g^2(y^1,s)=\sum_{n\ge0}\kappa_n s^n-\sum_{n\ge1}\kappa_{-n}s^n$, and $\kappa_0$ is the coefficient of the zero-order production $\varnothing\to Z$. Let $n_u$ be the largest production order and $n_d$ the largest degradation order. Degradation dominates if $n_d>n_u$, or if $n_d=n_u$ and $\kappa_{-n_d}$ and $\kappa_{n_u}$ are constants with $\kappa_{-n_d}>\kappa_{n_u}$. A root $\bar s$ of $g^2(\bar y^1,s)=0$ is non-degenerate if $\frac{d}{ds}g^2(\bar y^1,s)\big|_{s=\bar s}\neq0$.

**Theorem.** For a one-species downstream layer that is a birth-death network with $\kappa_0 > 0$ and dominating degradation (more degradation than production orders, or equal orders with larger constant degradation coefficient), whose steady-state equation $g^2(\bar y^1, s) = 0$ has a unique positive, non-degenerate root, the layers are dynamically composable.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Jiang, C. Gao, D. Dochain, "Structure-conditioned input-to-state stability for layer-by-layer molecular computations in parallel chemical reaction networks", *Automatica* 193 (2026), 113224, Theorem 5.1, <https://doi.org/10.1016/j.automatica.2026.113224> (preprint arXiv:2512.07116).
