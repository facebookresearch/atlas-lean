# Feedback SIR equilibria are disease-free

This page concerns the instantaneous feedback-controlled SIR model with homogeneous mixing. It asks whether the control can hold the epidemic at a fixed positive prevalence, that is, which equilibria the controlled system has.

**Model.** Let $S(t)$ and $I(t)$ be the susceptible and infected fractions of a population of total mass $1$. Let $\beta$ be the constant contact rate, $\gamma$ the recovery rate and $\kappa$ the control penalty. Let $\psi\colon [0, 1] \to \mathbb{R}_+$ be an increasing "perception" function of the infected total (for example $\psi(I) = I^q/q$), with derivative $\psi'$. An equilibrium is a point $(S^*, I^*)$ at which both right-hand sides below vanish.

**Proposition.** For $S' = -\big(\beta - S I \psi'(I)/\kappa\big) S I$, $I' = -S' - \gamma I$ with $\gamma, \kappa > 0$, the only equilibria have $I^* = 0$: the control flattens the epidemic curve but cannot hold a positive prevalence fixed.

## Expansion

A positive equilibrium needs both $\kappa\beta = S^* I^* \psi'(I^*)$ and $\big(\kappa\beta - S^* I^*\psi'(I^*)\big)S^* I^* = \kappa\gamma I^*$, which together give $\kappa\gamma I^* = 0$ and so force $\gamma = 0$.

## Sources

- G. Albi, L. Pareschi, M. Zanella, "Control with uncertain data of socially structured compartmental epidemic models", *Journal of Mathematical Biology* 82 (2021) 63, section "Feedback controlled compartmental models", equilibrium analysis of Eq. (15). <https://doi.org/10.1007/s00285-021-01617-y> (PMC8141280).
