# Periodic bolus concentration without accumulation

The drug concentration $u(t)$ when a
bolus every $\tau$ resets it to $\zeta$, after which it is eliminated at rate `lam`
($\lambda_d$): the solution `amount lam 0 ζ` of the one-compartment washout equation
$u' = -\lambda_d u$ with $u(0) = \zeta$, evaluated at $t - \tau \lfloor t / \tau \rfloor$, which for
$\tau > 0$ is the time elapsed since the last multiple of $\tau$.

## Sources

- X. Li, L. Qian, M. L. Bittner and E. R. Dougherty, *A systems biology approach in therapeutic response study for different dosing regimens: a modeling study of drug effects on tumor growth using hybrid systems*, Cancer Informatics 11 (2012), 41–60, Eq. (15) and Fig. 1.
