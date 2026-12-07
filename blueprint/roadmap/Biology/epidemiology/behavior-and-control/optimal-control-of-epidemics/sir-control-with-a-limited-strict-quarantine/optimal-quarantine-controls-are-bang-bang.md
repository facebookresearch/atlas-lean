# Optimal quarantine controls are bang-bang

This page concerns the form of optimal controls for an SIR epidemic whose reproduction number is controlled between a strict and a mild quarantine level, with the strict level available for a limited time. It also concerns how the control is read off from the switching function of Pontryagin's principle.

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

**Pontryagin's principle.** Add the state $v(t) = \int_0^t \sigma(s)\, ds$, so that the budget becomes the terminal constraint $v(T) \ge \sigma_m T + (\sigma_s - \sigma_m)\tau$. The Hamiltonian is

$$
H(x, y, v, \sigma, \lambda) = \lambda_0 \kappa \sigma - \lambda_1 \gamma \sigma x y + \lambda_2 (\gamma \sigma x y - \gamma y) + \lambda_3 \sigma ,
$$

where $\lambda_0 \ge 0$ is the cost multiplier and $\lambda = (\lambda_1, \lambda_2, \lambda_3)$ is the absolutely continuous adjoint variable. For an optimal control, Pontryagin's principle provides $\lambda_0$, $\lambda$ and a constant multiplier $\beta \ge 0$ of the budget constraint, not all zero. By normality the cost multiplier can be taken equal to $1$. A control is bang-bang when it takes only the values $\sigma_s$ and $\sigma_m$, up to a null set; a singular arc is an interval on which the switching function vanishes identically.

**Lemma.** With the cost multiplier equal to $1$, every optimal control is bang-bang: there are no singular arcs, and $\sigma^*(t) = \sigma_m$ where the switching function

$$
\phi(t) = \kappa + \beta + \gamma\, x^*(t)\, y^*(t)\, \big(\lambda_2(t) - \lambda_1(t)\big)
$$

is positive and $\sigma^*(t) = \sigma_s$ where it is negative. Here $\beta \ge 0$ is the constant multiplier of the budget constraint and $(\lambda_1, \lambda_2)$ solve

$$
\lambda_1' = (\lambda_1 - \lambda_2)\, \gamma \sigma y, \qquad \lambda_2' = (\lambda_1 - \lambda_2)\, \gamma \sigma x + \gamma \lambda_2,
$$

with terminal values given by the partial derivatives of the final size,

$$
\lambda_1(T) = \frac{\partial x_\infty}{\partial x(T)} = \frac{1 - \sigma_f x(T)}{x(T)} \cdot \frac{x_\infty}{1 - \sigma_f x_\infty}, \qquad \lambda_2(T) = \frac{\partial x_\infty}{\partial y(T)} = -\frac{\sigma_f x_\infty}{1 - \sigma_f x_\infty} < 0 .
$$

## Depends on

- [Solution of the Kermack–McKendrick SIR system](../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)
- [Limits and final size of the SIR epidemic](../../../sir-seir-and-sis-models/global-behaviour-of-the-sir-model/tendsto-final-size.md)
- [Normality of the limited-quarantine problem](normality-of-the-limited-quarantine-problem.md)

## Proof depends on

- [Limits and final size of the SIR epidemic](../../../sir-seir-and-sis-models/global-behaviour-of-the-sir-model/tendsto-final-size.md)
- [Normality of the limited-quarantine problem](normality-of-the-limited-quarantine-problem.md)

## Expansion

For constant $\sigma$ the quantity $x e^{-\sigma(x + y)}$ is conserved, and since $y \to 0$ the final size satisfies $x_\infty e^{-\sigma x_\infty} = x e^{-\sigma(x+y)}$, which the Lambert $W$ function inverts. On a singular arc $\phi' = \gamma x y \lambda_1 = 0$ would give $\lambda_1 = \lambda_2 = 0$ on an interval and then everywhere, contradicting the terminal values.

## Sources

- R. Balderrama, J. Peressutti, J. P. Pinasco, F. Vazquez, C. Sánchez de la Vega, "Optimal control for a SIR epidemic model with limited quarantine", Scientific Reports 12 (2022), 12583; Methods section, Lemma 2. <https://doi.org/10.1038/s41598-022-16619-z> (PMCID: PMC9307862).
