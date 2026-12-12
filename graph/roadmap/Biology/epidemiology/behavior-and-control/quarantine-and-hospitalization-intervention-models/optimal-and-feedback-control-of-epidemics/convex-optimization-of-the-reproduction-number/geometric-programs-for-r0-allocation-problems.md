# Geometric programs for R0 allocation problems

This page is about allocating resources that change the parameters of a linearized compartmental epidemic model. One goal is the lowest cost that keeps the basic reproduction number $R_0$ under a cap. The other is the smallest $R_0$ within a budget. The question is whether both problems can be posed as geometric programs.

**Setting.** As in [Characterizations of the reproduction number R0](characterizations-of-the-reproduction-number-r0.md), the infected states $x \in \mathbb{R}^n$ of a compartmental epidemic model linearized at a disease-free equilibrium obey $\dot x = (F + V)x$. Here $F \ge 0$ collects new infections and $V = V_{od} - V_d$ is Metzler (nonnegative off-diagonal entries) and Hurwitz (all eigenvalues with negative real part), with $V_d \ge 0$ diagonal and $V_{od} \ge 0$ with zero diagonal.

A monomial is a map $a\,z_1^{b_1}\cdots z_m^{b_m}$ of positive variables, with $a > 0$ and real $b_i$. A posynomial is a sum of monomials. A geometric program minimizes a posynomial subject to posynomial constraints $\le 1$ and monomial constraints $= 1$.

Let a resource vector $\theta \in \mathbb{R}^k$, $\theta \ge 0$, act on the parameters. Suppose that $F(\theta)$, $V_{od}(\theta)$, the cost $c(\theta)$ and the constraints $h(\theta) \le \mathbf{1}_q$ are entrywise posynomials, where $\mathbf{1}_q$ is the vector of $q$ ones. Suppose also that $V_d(\theta)$ is entrywise a monomial, that the feasible set $\{\theta \ge 0 : h(\theta) \le \mathbf{1}_q\}$ is bounded, and that $V_{od}(\theta) - V_d(\theta)$ is Hurwitz on it. On that set, $R_0(\theta) = \rho(-F(\theta)(V_{od}(\theta) - V_d(\theta))^{-1})$, where $\rho$ is the spectral radius.

For $r > 0$ and $w \in \mathbb{R}^n$ with every entry positive ($w > 0$), let $p(r, w, \theta) = \operatorname{diag}(r V_d(\theta) w)^{-1}(F(\theta) + r V_{od}(\theta))w$. Here $\operatorname{diag}(y)$ is the diagonal matrix with diagonal $y$, and vector inequalities hold entrywise. Given $r_{\max} > 0$, $c_{\max} > 0$ and a slack $\tau \ge 0$, the geometric programs in $(r, w, \theta)$ are:

1. minimize $c(\theta)$ subject to $p(r, w, \theta) \le \mathbf{1}_n$, $h(\theta) \le \mathbf{1}_q$ and $r \le r_{\max} + \tau$;
2. minimize $r$ subject to $p(r, w, \theta) \le \mathbf{1}_n$, $h(\theta) \le \mathbf{1}_q$ and $c(\theta) \le c_{\max}$.

**Theorem.** Under these assumptions, the $R_0$-constrained problem $\min\{c(\theta) : h(\theta) \le \mathbf{1}_q,\ R_0(\theta) \le r_{\max}\}$ and the budget-constrained problem $\min\{R_0(\theta) : h(\theta) \le \mathbf{1}_q,\ c(\theta) \le c_{\max}\}$ are equivalent (the first as a limit of geometric programs with slack $\tau \to 0^+$) to geometric programs in $(r, w, \theta)$.

## Depends on

- [Characterizations of the reproduction number R0](characterizations-of-the-reproduction-number-r0.md)

## Proof depends on

- [Characterizations of the reproduction number R0](characterizations-of-the-reproduction-number-r0.md)

## Expansion

Substituting the geometric program characterization of $R_0(\theta)$ into the allocation problems yields geometric programs. In numerical vaccine and antidote examples, targeting $R_0$ gives qualitatively different allocations from targeting the spectral abscissa of $F + V$.

## Sources

- Kevin D. Smith, Francesco Bullo, "Convex Optimization of the Basic Reproduction Number", IEEE Transactions on Automatic Control (2022), 1–8, <https://doi.org/10.1109/tac.2022.3212012>. Published version of arXiv:2109.07643, cited next; locators there refer to the arXiv version.
- Kevin D. Smith, Francesco Bullo, *Convex Optimization of the Basic Reproduction Number*, arXiv 2021. Theorem 2 (Geometric Program Transcription), with Assumption 2, Definition 2 and Problems 1–2. <https://doi.org/10.48550/arXiv.2109.07643>
