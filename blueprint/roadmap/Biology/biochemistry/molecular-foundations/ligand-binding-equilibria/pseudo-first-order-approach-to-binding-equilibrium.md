# Pseudo-first-order approach to binding equilibrium

When the free ligand concentration is held constant, the complex concentration of $R + L \rightleftharpoons RL$ relaxes exponentially to equilibrium with observed rate $k_{\mathrm{obs}} = k_{\mathrm{on}} c + k_{\mathrm{off}}$, which is minimized at $c = 0$ where $k_{\mathrm{obs}} = k_{\mathrm{off}}$.

**Setting.** Work in the clamped-ligand kinetic [one-step mass-action ligand-binding model](one-step-mass-action-binding-model.md) with $k_{\mathrm{on}} > 0$, $k_{\mathrm{off}} > 0$, $K_d = k_{\mathrm{off}}/k_{\mathrm{on}}$, total receptor $R_T > 0$, constant free ligand concentration $c \ge 0$, observed rate $k_{\mathrm{obs}} = k_{\mathrm{on}} c + k_{\mathrm{off}} > 0$, and initial complex concentration $y_0 \in [0, R_T]$. Consider a function $y : \mathbb{R} \to \mathbb{R}$ with $y(0) = y_0$ that is a [solution of the constant-input relaxation equation on the half-line](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-solution.md) for $y' = k_{\mathrm{on}} c R_T - k_{\mathrm{obs}} y$ on $[0, \infty)$.

**Theorem.**

1. *Unique explicit solution and invariance.* For every $t \ge 0$, $y(t)$ is uniquely given by

    $$
    y(t) = y_\infty + (y_0 - y_\infty)\,e^{-k_{\mathrm{obs}} t}, \qquad y_\infty = \frac{R_T c}{c + K_d},
    $$

    where $y_\infty / R_T$ is the [equilibrium occupancy of one class of independent binding sites](single-class-binding-isotherm.md) at $[L] = c$, and $y(t) \in [0, R_T]$ for all $t \ge 0$.

2. *Half-time and lower rate bound.* For every $t \ge 0$, the deviation from equilibrium satisfies

    $$
    y\big(t + (\ln 2)/k_{\mathrm{obs}}\big) - y_\infty = \frac{1}{2}\big(y(t) - y_\infty\big),
    $$

    so after five half-times ($t = 5(\ln 2)/k_{\mathrm{obs}}$) the deviation is $2^{-5} = 1/32$ of $y_0 - y_\infty$. Moreover, $k_{\mathrm{obs}} \ge k_{\mathrm{off}}$ for every $c \ge 0$, with equality if and only if $c = 0$.

## Depends on

- [One-step mass-action ligand-binding model](one-step-mass-action-binding-model.md)
- [Equilibrium occupancy of one class of independent binding sites](single-class-binding-isotherm.md)
- [Solutions of the constant-input relaxation equation on the half-line](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-solution.md)

## Proof depends on

- [Uniqueness of solutions of the constant-input relaxation equation](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-amount.md)
- [Explicit solution of the constant-input relaxation equation](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/amount-eq-of-ne-zero.md)
- [Nonnegativity of the constant-input relaxation solution](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/amount-nonneg.md)

## Proof sketch

With constant input $R = k_{\mathrm{on}} c R_T \ge 0$ and removal rate $k = k_{\mathrm{obs}} > 0$, [uniqueness of solutions of the constant-input relaxation equation](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-amount.md) and [explicit solution of the constant-input relaxation equation](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/amount-eq-of-ne-zero.md) yield $y(t) = (R/k) + (y_0 - R/k) e^{-k t}$ for all $t \ge 0$. Dividing numerator and denominator of $R/k = k_{\mathrm{on}} c R_T/(k_{\mathrm{on}} c + k_{\mathrm{off}})$ by $k_{\mathrm{on}}$ gives $y_\infty = R_T c/(c + K_d) \in [0, R_T]$. Since $e^{-k_{\mathrm{obs}} t} \in (0, 1]$ for $t \ge 0$, $y(t)$ is a convex combination of $y_0$ and $y_\infty$ (or equivalently follows from [nonnegativity of the constant-input relaxation solution](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/amount-nonneg.md) applied to $y$ and $R_T - y$), so $y(t) \in [0, R_T]$. Evaluating $e^{-k_{\mathrm{obs}} \cdot (\ln 2)/k_{\mathrm{obs}}} = 1/2$ and $k_{\mathrm{obs}} - k_{\mathrm{off}} = k_{\mathrm{on}} c \ge 0$ gives part 2.

## Sources

- I. Jarmoskaite, I. AlSadhan, P. P. Vaidyanathan and D. Herschlag, "How to measure and evaluate binding affinities", *eLife* 9 (2020), e57264, <https://doi.org/10.7554/eLife.57264> (PMC7452723): section "Vary incubation time to test for equilibration" (Eqs. (1)–(2), $k_{\mathrm{equil}} = k_{\mathrm{on}}[P] + k_{\mathrm{off}}$, low-concentration limit $k_{\mathrm{off}}$, and five half-lives equilibration benchmark).
- E. C. Hulme and M. A. Trevethick, "Ligand binding assays at equilibrium: validation and interpretation", *British Journal of Pharmacology* 161(6) (2010), 1219–1237, <https://doi.org/10.1111/j.1476-5381.2009.00604.x> (PMC3000649): section "Time-course of binding and dissociation" (rate equation, single-exponential time course Eq. (2), and $k_{\mathrm{obs}} = k_{\mathrm{on}}[L] + k_{\mathrm{off}}$).
