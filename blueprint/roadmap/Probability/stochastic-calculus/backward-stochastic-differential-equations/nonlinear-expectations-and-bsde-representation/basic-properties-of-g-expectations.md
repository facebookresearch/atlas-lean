# Basic properties of g-expectations

Let $\mathcal{E}_g$ be the [g-expectation](g-expectation.md) of a driver $g$ with constants $C_0, \mu$, on the augmented filtration $(\mathcal{F}_t)_{0 \le t \le T}$ of a real Brownian motion. A square-integrable adapted process $(Y_t)$ is a *g-martingale* (*g-supermartingale*, *g-submartingale*) if $\mathcal{E}_g[Y_t \mid \mathcal{F}_s] = Y_s$ (respectively $\le$, $\ge$) for all $s \le t$.

**Theorem.** For $X, X_1, X_2 \in L^2(\Omega, \mathcal{F}_T, P)$:

1. $\mathcal{E}_g[c] = c$ for constants $c$; if $X_1 \ge X_2$ almost surely, then $\mathcal{E}_g[X_1 \mid \mathcal{F}_t]$ $\ge \mathcal{E}_g[X_2 \mid \mathcal{F}_t]$, and if moreover $P(X_1 > X_2) > 0$, then $\mathcal{E}_g[X_1] > \mathcal{E}_g[X_2]$ and

    $$
    P(\mathcal{E}_g[X_1 \mid \mathcal{F}_t] > \mathcal{E}_g[X_2 \mid \mathcal{F}_t]) > 0 .
    $$

2. If $X$ is $\mathcal{F}_t$-measurable, $\mathcal{E}_g[X \mid \mathcal{F}_t] = X$; for stopping times $\sigma, \tau \le T$,

    $$
    \mathcal{E}_g[\mathcal{E}_g[X \mid \mathcal{F}_\tau] \mid \mathcal{F}_\sigma] = \mathcal{E}_g[X \mid \mathcal{F}_{\tau \wedge \sigma}] ;
    $$

    and $\mathcal{E}_g[\mathbf{1}_A X \mid \mathcal{F}_t]$ $= \mathbf{1}_A \mathcal{E}_g[X \mid \mathcal{F}_t]$ for $A \in \mathcal{F}_t$.

3. $\mathcal{E}_g[X \mid \mathcal{F}_t]$ is the unique $\eta \in L^2(\Omega, \mathcal{F}_t, P)$ with $\mathcal{E}_g[\mathbf{1}_A X] = \mathcal{E}_g[\mathbf{1}_A \eta]$ for all $A \in \mathcal{F}_t$. In particular $\mathcal{E}_g$ is an [$\mathcal{F}$-expectation](filtration-consistent-nonlinear-expectations.md) whose conditional expectations are the conditional g-expectations.
4. $\mathcal{E}_g[X + \eta \mid \mathcal{F}_t]$ $= \mathcal{E}_g[X \mid \mathcal{F}_t] + \eta$ for all $t$ and all $\eta \in L^2(\Omega, \mathcal{F}_t, P)$ if and only if $g$ does not depend on $y$.
5. If $g$ does not depend on $y$, then $\mathcal{E}_g[X + \eta] - \mathcal{E}_g[X] \le \mathcal{E}_\mu[\eta]$ for all $X, \eta$, where $\mathcal{E}_\mu$ is the g-expectation of $\mu |z|$.
6. $\mathcal{E}_{-\mu}[\eta \mid \mathcal{F}_t]$ $= -\mathcal{E}_\mu[-\eta \mid \mathcal{F}_t]$, where $\mathcal{E}_{-\mu}$ is the g-expectation of $-\mu |z|$.

*Proof of the first two claims of part 1 and of part 6.* Constants are preserved because $(c, 0)$ solves the equation with terminal value $c$, as $g(\cdot, y, 0) = 0$. Monotonicity of conditional g-expectations is the comparison theorem with $g_1 = g_2 = g$. For part 6, if $(y, z)$ solves $y_t = -\eta + \int_t^T \mu |z_s| \, ds - \int_t^T z_s \, dB_s$, then $(-y, -z)$ solves $-y_t$ $= \eta + \int_t^T (-\mu |{-z_s}|) \, ds - \int_t^T (-z_s) \, dB_s$, so by uniqueness $\mathcal{E}_{-\mu}[\eta \mid \mathcal{F}_t] = -y_t$ $= -\mathcal{E}_\mu[-\eta \mid \mathcal{F}_t]$. $\square$

## Depends on

- [g-expectation](g-expectation.md): drivers, g-expectations and conditional g-expectations.
- [Filtration-consistent nonlinear expectations](filtration-consistent-nonlinear-expectations.md): $\mathcal{F}$-expectations (part 3).

## Proof depends on

- [Existence and uniqueness for BSDEs with Lipschitz generators](../bsde-exists-unique.md): uniqueness, used for constants and part 6.
- [Comparison theorem for one-dimensional BSDEs](../bsde-comparison.md): monotonicity in part 1, and the domination in part 5.
- The proof uses the prerequisites listed under Expansion.

## Expansion

A sound expansion replaces this node by one result page for each of parts 1–6, each with the hypotheses that part needs, and gives those pages the following prerequisites as pages they link.

- The strict comparison theorem for BSDEs, for the strict monotonicity in part 1.
- The flow property of BSDE solutions at stopping times and the local property $\mathbf{1}_A y^X = y^{\mathbf{1}_A X}$ on $[t, T]$ for $A \in \mathcal{F}_t$, using $g(\cdot, y, 0) = 0$ (parts 2 and 3; the source takes these from Peng (1997)).
- The characterization of translation invariance by the independence of $g$ from $y$ (part 4; the source takes it from Briand, Coquet, Hu, Mémin and Peng (2000), Subsection 4.2).
- For part 5, writing $\mathcal{E}_g[X + \eta] - \mathcal{E}_g[X]$ as the initial value of the backward equation for the difference of the two solutions, whose driver $g(s, z_1) - g(s, z_2)$ is at most $\mu |z_1 - z_2|$, and comparing it with $\mathcal{E}_\mu[\eta]$ (Remark 4.1 of the source).

## Sources

- F. Coquet, Y. Hu, J. Mémin and S. Peng, “Filtration-consistent nonlinear expectations and related g-expectations”, *Probability Theory and Related Fields* 123 (2002), 1–27, <https://doi.org/10.1007/s004400100172>; publisher-hosted version of record (Springer): Section 2, Definitions 2.1–2.3, Propositions 2.1–2.3, condition (2.5), Lemma 2.1 and the identity after it; Section 3, Lemma 3.2; Section 4, Remark 4.1.
