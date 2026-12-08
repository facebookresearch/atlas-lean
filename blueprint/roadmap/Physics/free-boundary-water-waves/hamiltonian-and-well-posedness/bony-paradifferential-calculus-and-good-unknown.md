# Bony paradifferential calculus and Alinhac's good unknown

Bony's paradifferential calculus decomposes nonlinear products into low-high paraproducts and smoother remainders, while Alinhac's good unknown $U = \psi - T_B \eta$ cancels top-order boundary-flattening derivative losses in free-boundary water waves.

Let $d \ge 1$, let $m \in \mathbb{R}$, and let $\rho \ge 0$.

1. **Paradifferential operator:** For a symbol $a \in \Gamma^m_\rho(\mathbb{R}^d)$ (meaning $x \mapsto \partial_\xi^\alpha a(x, \xi)$ belongs to $W^{\rho,\infty}(\mathbb{R}^d)$ with $\|\partial_\xi^\alpha a(\cdot, \xi)\|_{W^{\rho,\infty}} \lesssim (1 + |\xi|)^{m - |\alpha|}$ for $|\xi| \ge 1/2$), the **Bony paradifferential operator** $T_a$ is defined on tempered distributions $u \in \mathcal{S}'(\mathbb{R}^d)$ by

$$
\widehat{T_a u}(\xi) := (2\pi)^{-d} \int_{\mathbb{R}^d} \chi(\xi - \zeta, \zeta) \, \widehat{a}(\xi - \zeta, \zeta) \, \chi_0(\zeta) \, \widehat{u}(\zeta) \, d\zeta,
$$

where $\chi(\theta, \zeta)$ is a smooth admissible frequency cutoff supported in $|\theta| \le \varepsilon_1 |\zeta|$ and equal to $1$ on $|\theta| \le \varepsilon_2 |\zeta|$ ($0 < \varepsilon_2 < \varepsilon_1 < 1$), $\chi_0$ vanishes near $0$ and equals $1$ for $|\zeta| \ge 1$, and $\widehat{a}(\cdot, \zeta)$ is the Fourier transform in $x$. For functions $a, u$, **Bony's paraproduct decomposition** defines the resonant remainder $R(a, u) := a u - T_a u - T_u a$.

2. **Alinhac's good unknown:** For a Zakharov–Craig–Sulem water-wave state $(\eta, \psi)$ with vertical free-surface velocity $B = (G(\eta)\psi + \nabla\eta \cdot \nabla\psi)/(1 + |\nabla\eta|^2)$, **Alinhac's good unknown** is

$$
U := \psi - T_B \eta.
$$

## Remarks

In Hölder–Zygmund spaces $C^\alpha \times C^\beta$ with $\alpha + \beta > 0$, the Bony remainder satisfies $R(a, u) \in C^{\alpha + \beta}$, while in $L^2$-based Sobolev spaces $H^\alpha(\mathbb{R}^d) \times H^\beta(\mathbb{R}^d)$ with $\alpha + \beta > 0$, it maps into $H^{\alpha + \beta - d/2}(\mathbb{R}^d)$ (Bony 1981, Section 2).

## Depends on

- [Zakharov–Craig–Sulem Hamiltonian formulation of water waves](zakharov-craig-sulem-hamiltonian-formulation.md)
- [Shape derivative and Taylor expansion of the Dirichlet–Neumann operator](dirichlet-neumann-shape-derivative-and-taylor-expansion.md)

## Proof depends on

None.

## Sources

- J.-M. Bony, *Calcul symbolique et propagation des singularités pour les équations aux dérivées partielles non linéaires*, Ann. Sci. Éc. Norm. Supér. (4) 14(2) (1981), 209–246, Sections 2–3, [DOI:10.24033/asens.1404](https://doi.org/10.24033/asens.1404).
- T. Alazard, N. Burq, and C. Zuily, *On the water-wave equations with surface tension*, Duke Math. J. 158(3) (2011), 413–499, Section 2, [DOI:10.1215/00127094-1345653](https://doi.org/10.1215/00127094-1345653).
