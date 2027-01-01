# Intein-charge integration and deterministic perfect adaptation

For an intein feedback
network with charge vector $q$ and coefficients $\mu,\theta$, let $(x,z)$ be a nonnegative
solution of the reaction equation for $t\ge 0$, with plant output $x_L$ and controller state
$z$. At every such time the change in $q^\top z$ from time zero is the integral of
$q^\top\mu+(q^\top\theta)x_L$. If the whole trajectory converges to a finite limit, then
$x_L$ tends to $-q^\top\mu/(q^\top\theta)>0$. The other reaction rates are arbitrary subject
to the feedback conditions, so the conclusion applies for every choice of plant parameters
and constant disturbance preserving those conditions.

## Sources

- S. Anastassov, M. Filo, C. H. Chang and M. Khammash, *A cybergenetic framework for engineering intein-mediated integral feedback control systems*, Nat Commun (2023), Theorem 1, Eqs. (1)–(3) and Remarks 1.1–1.2 (not read; unverified).
