# Watanabe-Strogatz constants of motion for identical phase oscillators

Identical phase oscillators with sinusoidal global coupling, started at distinct phases, have $N - 3$ constants of motion: their phases are images of fixed reference phases under a three-parameter family of circle maps, whose parameters obey a closed three-dimensional system.

Let $\dot\theta_j = f(t) + \operatorname{Im}\big(H(t) e^{-i\theta_j}\big)$, $j = 1, \dots, N$, where $f$ is real and $H$ complex, both continuous in $t$ and possibly depending on the state through symmetric functions of all phases, and suppose the initial phases are pairwise distinct (then they stay distinct) and $N \ge 4$. For four distinct points of the unit circle let $\mathrm{cr}(z_1, z_2, z_3, z_4) = \frac{(z_1 - z_3)(z_2 - z_4)}{(z_2 - z_3)(z_1 - z_4)}$.

**Theorem (Watanabe and Strogatz, 1994).** Under the hypotheses above, there are functions $\rho(t) \in [0,1)$, $\Phi(t), \Psi(t)$ and constants $\psi_1, \dots, \psi_N$ such that, as points of the unit circle,

$$
e^{i\theta_j(t)} = e^{i\Phi(t)}\, \frac{\rho(t) + e^{i(\psi_j - \Psi(t))}}{1 + \rho(t)\, e^{i(\psi_j - \Psi(t))}} \quad (j = 1, \dots, N), \qquad \begin{aligned} \dot\rho &= \tfrac{1 - \rho^2}{2}\, \operatorname{Re}\big(H e^{-i\Phi}\big), \\ \dot\Phi &= f + \tfrac{1 + \rho^2}{2\rho}\, \operatorname{Im}\big(H e^{-i\Phi}\big), \\ \dot\Psi &= \tfrac{1 - \rho^2}{2\rho}\, \operatorname{Im}\big(H e^{-i\Phi}\big), \end{aligned}
$$

valid while $0 < \rho < 1$ (the relation has no poles since $|\rho e^{i(\psi_j - \Psi)}| < 1$); this pole-free form is equivalent to Watanabe and Strogatz's tangent-half-angle relation wherever the tangents are finite. Equivalently, for $N \ge 4$ the $N - 3$ cross-ratios $\mathrm{cr}(z_1, z_2, z_3, z_j)$, $j = 4, \dots, N$, of $z_k = e^{i\theta_k}$ are constant and functionally independent. If some initial phases coincide, coinciding oscillators move together and the statements apply to the $N' \ge 3$ distinct phases with $N - 3$ replaced by $N' - 3$; with fewer than four distinct phases no cross-ratio constant exists.

## Depends on

None.

## Proof depends on

- [Inverse of a Möbius transformation](../../../../Analysis/complex-analysis/mobius-transformations/inverse-of-a-mobius-transformation.md)
- [Picard–Lindelöf theorem with an explicit existence interval](../../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The sinusoidally driven ensemble and its common-forcing form.
2. The Watanabe-Strogatz transformation and constancy of the reference phases psi_j.
3. Closed three-dimensional reduced dynamics and the N - 3 integrals as cross-ratios.

## Sources

- [S. Watanabe and S. H. Strogatz, *Constants of motion for superconducting Josephson arrays*, Physica D 74 (1994), 197-253](<https://doi.org/10.1016/0167-2789(94)90196-1>)
- [S. Watanabe and S. H. Strogatz, *Integrability of a globally coupled oscillator array*, Phys. Rev. Lett. 70 (1993), 2391-2394](https://doi.org/10.1103/PhysRevLett.70.2391)
