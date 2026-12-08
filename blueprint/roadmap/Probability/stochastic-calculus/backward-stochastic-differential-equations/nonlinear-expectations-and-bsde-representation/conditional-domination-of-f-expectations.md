# Conditional domination of F-expectations

Let $B$ be a Brownian motion with augmented filtration $(\mathcal{F}_t)_{0 \le t \le T}$, let $\mu > 0$, and let $\mathcal{E}_{\pm\mu}$ be the [g-expectations](g-expectation.md) of the drivers $\pm \mu |z|$. An [$\mathcal{F}$-expectation](filtration-consistent-nonlinear-expectations.md) $\mathcal{E}$ is *dominated by $\mathcal{E}_\mu$* if $\mathcal{E}[X + \eta] - \mathcal{E}[X] \le \mathcal{E}_\mu[\eta]$ for all $X, \eta \in L^2(\Omega, \mathcal{F}_T, P)$ (condition (4.1)), and *translation invariant* if $\mathcal{E}[X + \eta \mid \mathcal{F}_t]$ $= \mathcal{E}[X \mid \mathcal{F}_t] + \eta$ for all $t$, $X \in L^2(\Omega, \mathcal{F}_T, P)$ and $\eta \in L^2(\Omega, \mathcal{F}_t, P)$ (condition (4.4)).

**Theorem.** Let $\mathcal{E}$ be an $\mathcal{F}$-expectation satisfying (4.1) and (4.4).

1. For $\zeta \in L^2(\Omega, \mathcal{F}_T, P)$, $\mathcal{E}^\zeta[X] = \mathcal{E}[X + \zeta] - \mathcal{E}[\zeta]$ is an $\mathcal{F}$-expectation satisfying (4.1) and (4.4), with $\mathcal{E}^\zeta[X \mid \mathcal{F}_t]$ $= \mathcal{E}[X + \zeta \mid \mathcal{F}_t]$ $- \mathcal{E}[\zeta \mid \mathcal{F}_t]$.
2. If $\mathcal{E}_1$ and $\mathcal{E}_2$ are $\mathcal{F}$-expectations satisfying (4.1) and (4.4) with $\mathcal{E}_1[X] \le \mathcal{E}_2[X]$ for all $X$, then $\mathcal{E}_1[X \mid \mathcal{F}_t]$ $\le \mathcal{E}_2[X \mid \mathcal{F}_t]$ almost surely for all $t$ and $X$.
3. $\mathcal{E}_{-\mu}[X \mid \mathcal{F}_t]$ $\le \mathcal{E}[X \mid \mathcal{F}_t]$ $\le \mathcal{E}_\mu[X \mid \mathcal{F}_t]$ almost surely, for all $t$ and $X$; hence $\mathcal{E}_{-\mu}[\eta \mid \mathcal{F}_t]$ $\le \mathcal{E}[X + \eta \mid \mathcal{F}_t]$ $- \mathcal{E}[X \mid \mathcal{F}_t]$ $\le \mathcal{E}_\mu[\eta \mid \mathcal{F}_t]$.
4. There is $C > 0$ with

    $$
    \mathcal{E}\big[ \mathcal{E}[X + \eta \mid \mathcal{F}_t] - \mathcal{E}[X \mid \mathcal{F}_t] \big] \le C \|\eta\|_{L^2}
    $$

    for all $X, \eta$ and $t$.

*Proof.* Conditional properties of $\mathcal{E}$ (time consistency, the local property and the pasting rule) are from [conditional F-expectations are time-consistent and monotone](conditional-f-expectations-are-time-consistent-and-monotone.md).

1. $\mathcal{E}^\zeta$ is monotone with $\mathcal{E}^\zeta[c] = c$ by (4.4) at $t = 0$, and strictly monotone because $\mathcal{E}$ is. Write $G_t(X)$ $= \mathcal{E}[X + \zeta \mid \mathcal{F}_t]$ $- \mathcal{E}[\zeta \mid \mathcal{F}_t]$. Time consistency and (4.4) give $\mathcal{E}^\zeta[G_t(X)]$ $= \mathcal{E}[\mathcal{E}[X + \zeta \mid \mathcal{F}_t]]$ $- \mathcal{E}[\zeta] = \mathcal{E}^\zeta[X]$. For $A \in \mathcal{F}_t$, the pasting rule gives

    $$
    G_t(X \mathbf{1}_A) = \mathcal{E}[(X + \zeta) \mathbf{1}_A + \zeta \mathbf{1}_{A^c} \mid \mathcal{F}_t] - \mathcal{E}[\zeta \mid \mathcal{F}_t] = G_t(X) \mathbf{1}_A .
    $$

    So $\mathcal{E}^\zeta[G_t(X) \mathbf{1}_A]$ $= \mathcal{E}^\zeta[G_t(X \mathbf{1}_A)]$ $= \mathcal{E}^\zeta[X \mathbf{1}_A]$. (4.1) holds since $\mathcal{E}^\zeta[X + \eta] - \mathcal{E}^\zeta[X]$ $= \mathcal{E}[X + \zeta + \eta] - \mathcal{E}[X + \zeta]$, and (4.4) holds since $G_t(X + \eta) = G_t(X) + \eta$ for $\mathcal{F}_t$-measurable $\eta$.

2. For $Y \in L^2$, (4.4) and time consistency give $\mathcal{E}_1[Y - \mathcal{E}_1[Y \mid \mathcal{F}_t]]$ $= \mathcal{E}_1[0] = 0$, so

    $$
    0 \le \mathcal{E}_2[Y - \mathcal{E}_1[Y \mid \mathcal{F}_t]] = \mathcal{E}_2[\mathcal{E}_2[Y \mid \mathcal{F}_t] - \mathcal{E}_1[Y \mid \mathcal{F}_t]] .
    $$

    Fix $X$, let $\eta$ $= \mathcal{E}_2[X \mid \mathcal{F}_t]$ $- \mathcal{E}_1[X \mid \mathcal{F}_t]$ and $A = \{\eta < 0\} \in \mathcal{F}_t$. By the local property, $\eta \mathbf{1}_A$ $= \mathcal{E}_2[X \mathbf{1}_A \mid \mathcal{F}_t]$ $- \mathcal{E}_1[X \mathbf{1}_A \mid \mathcal{F}_t]$, so $\mathcal{E}_2[\eta \mathbf{1}_A] \ge 0$ with $Y = X \mathbf{1}_A$, while $\eta \mathbf{1}_A \le 0$ gives $\mathcal{E}_2[\eta \mathbf{1}_A] \le 0$. Strict monotonicity gives $\eta \mathbf{1}_A = 0$, that is $\eta \ge 0$.

3. By (4.1) with $X = 0$, $\mathcal{E}[\eta] \le \mathcal{E}_\mu[\eta]$; by (4.1) with $X = \eta$ and increment $-\eta$, $-\mathcal{E}[\eta] \le \mathcal{E}_\mu[-\eta]$, so $\mathcal{E}[\eta] \ge -\mathcal{E}_\mu[-\eta]$ $= \mathcal{E}_{-\mu}[\eta]$. The g-expectations $\mathcal{E}_{\pm\mu}$ are $\mathcal{F}$-expectations satisfying (4.1) and (4.4), so part 2 applies twice. The second statement is the first applied to $\mathcal{E}^X$ from part 1, which satisfies (4.1) and (4.4), at the variable $\eta$.
4. By part 3 for $\mathcal{E}^X$ and monotonicity,

    $$
    \mathcal{E}[\mathcal{E}[X + \eta \mid \mathcal{F}_t] - \mathcal{E}[X \mid \mathcal{F}_t]] = \mathcal{E}[\mathcal{E}^X[\eta \mid \mathcal{F}_t]] \le \mathcal{E}[\mathcal{E}_\mu[\eta \mid \mathcal{F}_t]] \le \mathcal{E}_\mu[\mathcal{E}_\mu[\eta \mid \mathcal{F}_t]] = \mathcal{E}_\mu[\eta] ,
    $$

    and $\mathcal{E}_\mu[\eta] \le C \|\eta\|_{L^2}$ by the estimate listed under Expansion. $\square$

## Depends on

- [Filtration-consistent nonlinear expectations](filtration-consistent-nonlinear-expectations.md): $\mathcal{F}$-expectations and their conditional expectations.
- [g-expectation](g-expectation.md): $\mathcal{E}_{\pm\mu}$.

## Proof depends on

- [Conditional F-expectations are time-consistent and monotone](conditional-f-expectations-are-time-consistent-and-monotone.md): time consistency, the local property and the pasting rule.
- [Basic properties of g-expectations](basic-properties-of-g-expectations.md): $\mathcal{E}_{\pm\mu}$ are $\mathcal{F}$-expectations satisfying (4.1) and (4.4), and $\mathcal{E}_{-\mu}[\eta] = -\mathcal{E}_\mu[-\eta]$ (part 3).
- The proof uses the prerequisite listed under Expansion.

## Expansion

A sound expansion replaces this node by one result page for each of parts 1–4, each with the hypotheses that part needs, and gives those pages the following prerequisites as pages they link.

- The bound $\mathcal{E}_\mu[\eta] \le C \|\eta\|_{L^2}$, from $E[\mathcal{E}_\mu[\eta \mid \mathcal{F}_t]^2]$ $\le e^{\mu^2 (T - t)} E[\eta^2]$ (Lemma 2.2 of the source, by Itô's formula and Gronwall's inequality), for part 4.

## Sources

- F. Coquet, Y. Hu, J. Mémin and S. Peng, “Filtration-consistent nonlinear expectations and related g-expectations”, *Probability Theory and Related Fields* 123 (2002), 1–27, <https://doi.org/10.1007/s004400100172>; publisher-hosted version of record (Springer): Section 4, the definition (4.5), Lemmas 4.3–4.6 with their proofs, and Lemma 4.1.
