# Existence of an optimal quarantine control

This page concerns an SIR epidemic controlled through its reproduction number, with a strict quarantine that may be used only for a limited time. It asks whether the problem of maximizing the final susceptible fraction plus a linear quarantine-cost term has a solution among measurable controls.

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

**Proposition.** An optimal control exists.

## Depends on

- [Solution of the Kermack–McKendrick SIR system](../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)
- [Limits and final size of the SIR epidemic](../../../sir-seir-and-sis-models/global-behaviour-of-the-sir-model/tendsto-final-size.md)

## Proof depends on

- [Solution of the Kermack–McKendrick SIR system](../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)
- [Limits and final size of the SIR epidemic](../../../sir-seir-and-sis-models/global-behaviour-of-the-sir-model/tendsto-final-size.md)

## Expansion

For constant $\sigma$ the quantity $x e^{-\sigma(x + y)}$ is conserved, and since $y \to 0$ the final size satisfies $x_\infty e^{-\sigma x_\infty} = x e^{-\sigma(x+y)}$, which the Lambert $W$ function inverts. Adding the state $v(t) = \int_0^t \sigma$ turns the budget into the terminal constraint $v(T) \ge \sigma_m T + (\sigma_s - \sigma_m)\tau$; existence follows from a Filippov-type theorem because the running cost $\kappa\sigma$ is continuous and convex and the controlled vector field is affine in $\sigma$.

## Sources

- R. Balderrama, J. Peressutti, J. P. Pinasco, F. Vazquez, C. Sánchez de la Vega, "Optimal control for a SIR epidemic model with limited quarantine", Scientific Reports 12 (2022), 12583; Methods section, Proposition 1. <https://doi.org/10.1038/s41598-022-16619-z> (PMCID: PMC9307862).
