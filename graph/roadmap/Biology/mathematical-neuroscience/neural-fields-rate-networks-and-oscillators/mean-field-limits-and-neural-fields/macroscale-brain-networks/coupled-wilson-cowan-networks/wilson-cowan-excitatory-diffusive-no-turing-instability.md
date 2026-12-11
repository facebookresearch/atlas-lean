# Absence of Turing instability under purely excitatory diffusive Wilson–Cowan coupling

In a diffusively coupled homogeneous Wilson–Cowan connectome network with long-range excitatory coupling only, every nonzero Laplacian eigenmode decreases the modal trace and increases the modal determinant, so any linearly stable uniform equilibrium remains stable for all coupling strengths.

**Theorem.** In the diffusively coupled homogeneous refractory-free Wilson–Cowan network with $s_E, s_I > 0$, $\tau_E, \tau_I > 0$, $c_{II} \ge 0$, $\kappa \ge 0$, and nonnegative Laplacian eigenvalues $0 = \mu_1 \le \mu_2 \le \dots \le \mu_N$, each $2 \times 2$ eigenmode Jacobian block $J_m$ ($m = 1, \dots, N$) satisfies

$$
\operatorname{tr}(J_m) = \operatorname{tr}(J_0) - \frac{\kappa\, s_E}{\tau_E}\,\mu_m \le \operatorname{tr}(J_0),
$$

$$
\det(J_m) = \det(J_0) + \frac{\kappa\, s_E\,(c_{II} s_I + 1)}{\tau_E\,\tau_I}\,\mu_m \ge \det(J_0).
$$

Consequently, if the isolated Wilson–Cowan node is linearly stable ($\operatorname{tr}(J_0) < 0$ and $\det(J_0) > 0$), then every eigenmode block $J_m$ is Hurwitz for every $\kappa \ge 0$: purely excitatory diffusive coupling cannot induce a diffusion-driven Turing instability, and strictly increases modal damping whenever $\kappa > 0$ and $\mu_m > 0$.

**Derivation.** Direct evaluation of the trace and determinant of $J_m = J_0 - \operatorname{diag}(\kappa\mu_m s_E/\tau_E, 0)$ subtracts $\kappa\mu_m s_E/\tau_E \ge 0$ from the $(1, 1)$ entry, lowering $\operatorname{tr}(J_m)$ by that amount and adding $+(\kappa\mu_m s_E/\tau_E)((c_{II} s_I + 1)/\tau_I) \ge 0$ to $\det(J_m)$. (By contrast, network Turing instability in Othmer–Scriven theory requires coupling through the inhibitory population as well, at an unequal diffusion rate.)

## Depends on

- [Eigenmode block-diagonalization of a diffusively coupled Wilson–Cowan network](wilson-cowan-network-eigenmode-block-diagonalization.md)

## Proof depends on

- [Eigenmode block-diagonalization of a diffusively coupled Wilson–Cowan network](wilson-cowan-network-eigenmode-block-diagonalization.md)

## Sources

- H. G. Othmer and L. E. Scriven, "Instability and dynamic pattern in cellular networks," *Journal of Theoretical Biology* 32(3) (1971), 507–537. <https://doi.org/10.1016/0022-5193(71)90154-8>
- G. B. Ermentrout and D. H. Terman, *Mathematical Foundations of Neuroscience*, Springer, 2010, Ch. 11. <https://doi.org/10.1007/978-0-387-87708-2>
