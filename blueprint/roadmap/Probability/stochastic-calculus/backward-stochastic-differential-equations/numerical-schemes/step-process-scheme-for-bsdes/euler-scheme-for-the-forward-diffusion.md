# Euler scheme for the forward diffusion

In the setting of the [decoupled FBSDE with a path-dependent terminal value](decoupled-fbsde-with-a-path-dependent-terminal-value.md),
let $\pi : 0 = t_0 < t_1 < \dots < t_n = T$ be a partition, $\Delta t_i = t_i - t_{i-1}$, $|\pi| = \max_i\Delta t_i$ and $\pi(t) = t_{i-1}$ for
$t \in [t_{i-1}, t_i)$. The *Euler scheme* $X^{\pi}$ is the continuous adapted process with $X^{\pi}_0 = x$ and

$$
X^{\pi}_t = X^{\pi}_{t_{i-1}} + b(t_{i-1}, X^{\pi}_{t_{i-1}})(t - t_{i-1}) + \sigma(t_{i-1}, X^{\pi}_{t_{i-1}})(W_t - W_{t_{i-1}}),\qquad t \in [t_{i-1}, t_i],\ i = 1, \dots, n,
$$

Its
*step process* is $\hat X^{\pi}_t = X^{\pi}_{\pi(t)}$ for $t \in [0, T)$, and $\hat X^{\pi}_T = X^{\pi}_T$.

## Depends on

- [Decoupled FBSDE with a path-dependent terminal value](decoupled-fbsde-with-a-path-dependent-terminal-value.md)

## Proof depends on

None. This page is a definition; it asserts nothing that needs a proof.

## Sources

- J. Zhang, "A numerical scheme for BSDEs", *The Annals of Applied Probability* 14(1):459–488, 2004, <https://doi.org/10.1214/aoap/1075828058>, Section 4, equations (4.1) and (4.2); the explicit recursion is (4.1) with its integrands constant on each $[t_{i-1}, t_i)$. The value of $\hat X^{\pi}$ at $T$ is fixed here so that $\Phi(\hat X^{\pi})$ uses the last Euler value.
