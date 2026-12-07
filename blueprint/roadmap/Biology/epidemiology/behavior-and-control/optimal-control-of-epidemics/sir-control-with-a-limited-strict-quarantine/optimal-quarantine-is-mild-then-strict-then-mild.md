# Optimal quarantine is mild, then strict, then mild

This page concerns the time course of an optimal quarantine policy for an SIR epidemic when the strict quarantine may be used only for a limited time. It asks in which order mild and strict quarantine are used over the intervention window.

**Model.** Let $x, y$ be the susceptible and infected fractions of an SIR epidemic with recovery rate $\gamma > 0$ and a controlled reproduction number $\sigma(t)$:

$$
x' = -\gamma \sigma(t)\, x y, \qquad y' = \gamma \sigma(t)\, x y - \gamma y, \qquad (x(0), y(0)) = (x_0, y_0),\ x_0 > 0,\ y_0 > 0,\ x_0 + y_0 \le 1 .
$$

On the intervention window $[0, T]$ the control is a measurable $\sigma : [0, T] \to [\sigma_s, \sigma_m]$, where $\sigma_s$ is a strict quarantine and $\sigma_m$ a mild one; after $T$ restrictions are lifted and $\sigma \equiv \sigma_f$, with $0 \le \sigma_s < \sigma_m \le \sigma_f$. The strict level may be used for at most a fixed time $\tau \in (0, T)$, imposed through the budget

$$
\int_0^T \sigma(t)\, dt \ \ge\ \sigma_s \tau + \sigma_m (T - \tau),
$$

which forces $\lvert\{t : \sigma(t) = \sigma_s\}\rvert \le \tau$. Let $x_\infty(x, y, \sigma_f) = -\sigma_f^{-1} W_0\big(-\sigma_f\, x\, e^{-\sigma_f (x + y)}\big)$ be the eventual susceptible fraction of the uncontrolled flow started at $(x, y)$, with $W_0$ the principal branch of the Lambert $W$ function. For a cost weight $\kappa \ge 0$ the objective is

$$
\max_{\sigma}\ J(\sigma) = x_\infty\big(x(T), y(T), \sigma_f\big) + \kappa \int_0^T \sigma(t)\, dt .
$$

An optimal control is a measurable control $\sigma^*$ with values in $[\sigma_s, \sigma_m]$ that satisfies the budget and maximizes $J$; $(x^*, y^*)$ denotes its state.

**Theorem.** In this problem every optimal control is mild, then strict, then mild:

$$
\sigma^*(t) = \begin{cases} \sigma_m, & 0 \le t < t_1, \\ \sigma_s, & t_1 \le t < t_1 + \eta, \\ \sigma_m, & t_1 + \eta \le t \le T, \end{cases} \qquad 0 \le \eta \le \tau,
$$

where $t_1$ is the time the strict quarantine starts and $\eta$ is its length, so the strict quarantine is switched on at most once, and the problem reduces to maximizing a function of the two numbers $(t_1, \eta)$ over $\{0 \le \eta \le \tau,\ 0 \le t_1 \le T - \eta\}$.

## Depends on

- [Solution of the Kermack–McKendrick SIR system](../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)
- [Limits and final size of the SIR epidemic](../../../sir-seir-and-sis-models/global-behaviour-of-the-sir-model/tendsto-final-size.md)

## Proof depends on

- [Optimal quarantine controls are bang-bang](optimal-quarantine-controls-are-bang-bang.md)
- [Switching function changes sign at most twice](switching-function-changes-sign-at-most-twice.md)

## Expansion

Combined with the budget, at most two switches means a single strict interval of length at most $\tau$.

## Sources

- R. Balderrama, J. Peressutti, J. P. Pinasco, F. Vazquez, C. Sánchez de la Vega, "Optimal control for a SIR epidemic model with limited quarantine", Scientific Reports 12 (2022), 12583; Methods section, Theorem 1. <https://doi.org/10.1038/s41598-022-16619-z> (PMCID: PMC9307862).
