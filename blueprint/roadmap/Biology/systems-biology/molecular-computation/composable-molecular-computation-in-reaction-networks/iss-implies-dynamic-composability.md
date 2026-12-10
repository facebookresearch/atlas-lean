# ISS implies dynamic composability

This page concerns two molecular computers run as layers, where the downstream layer reads the upstream layer's output while both run in parallel. It asks when input-to-state stability of the downstream dynamics lets the layers reach the composite result without waiting.

**Setting.** A mass-action chemical reaction computer (msCRC) is a mass-action reaction network whose species are split into input species and output species. An msCRC $\mathscr{C}^1$, with input concentrations $x^1$ and output concentrations $y^1$, computes a value $\bar y^1$ as the limit of its output species $y^1$ under $\dot x^1 = f^1(x^1,y^1)$, $\dot y^1 = g^1(x^1,y^1)$. A second msCRC $\mathscr{C}^2$, with output concentrations $y^2$, reads $y^1$ as its input, $\dot y^2 = g^2(y^1, y^2)$, and computes $\bar y^2$ from the input value $\bar y^1$. Throughout, the layers are composable (the output species of $\mathscr{C}^1$ are the input species of $\mathscr{C}^2$, and no output species of $\mathscr{C}^2$ is an input species of $\mathscr{C}^1$) and satisfy two standing assumptions: (A.1) run separately, $\mathscr{C}^1$ follows $\dot x^1=f^1(x^1,y^1)$, $\dot y^1=g^1(x^1,y^1)$ from $(x^1_0,y^1_0)$, and $\mathscr{C}^2$ follows $\dot x^2=0$, $\dot y^2=g^2(x^2,y^2)$ from $x^2(0)=\bar y^1$, $y^2(0)=y^2_0$, where $x^2$ are the concentrations of its input species, so its input species act as catalysts; (A.2) along these separate runs $y^1(t)\to\bar y^1$ and $y^2(t)\to\bar y^2$. The coupled system is $\dot x^1=f^1(x^1,y^1)$, $\dot y^1=g^1(x^1,y^1)$, $\dot y^2=g^2(y^1,y^2)$ from $(x^1_0,y^1_0,y^2_0)$. The two layers are *dynamically composable* if, running all reactions in parallel as the coupled system,

$$\lim_{t\to\infty}\bigl(y^1(t), y^2(t)\bigr) = (\bar y^1, \bar y^2),$$

i.e. the downstream layer need not wait for the upstream layer to finish.

The $y^2$-part of the coupled system is the equation $\dot y^2=g^2(y^1(t),y^2)$, read as a system with state $y^2$ driven by the input $y^1(t)$. It is ISS (input-to-state stable) with respect to $(\bar y^1,\bar y^2)$ if there are a function $\beta(r,t)$, of class $\mathcal{K}$ in $r$ and decreasing to $0$ in $t$, and a class $\mathcal{K}$ function $\gamma$ (continuous, strictly increasing, zero at $0$) with $|y^2(t)-\bar y^2|\le\beta(|y^2_0-\bar y^2|,t)+\gamma\bigl(\sup_{0\le\tau\le t}|y^1(\tau)-\bar y^1|\bigr)$ for all $t\ge0$.

**Theorem.** Under (A.1) and (A.2), if the $y^2$-part of the coupled system is ISS with respect to $(\bar y^1,\bar y^2)$, the two layers are dynamically composable.

## Depends on

None.

## Proof depends on

None.

## Expansion

Composability is an asymptotically autonomous problem: the downstream layer sees an input converging to $\bar y^1$, and ISS converts input convergence into state convergence.

## Sources

- R. Jiang, C. Gao, D. Dochain, "Structure-conditioned input-to-state stability for layer-by-layer molecular computations in parallel chemical reaction networks", *Automatica* 193 (2026), 113224, Theorem 3.1 (cited from Jiang et al. 2025a), <https://doi.org/10.1016/j.automatica.2026.113224> (preprint arXiv:2512.07116).
