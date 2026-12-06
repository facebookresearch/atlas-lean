# Onsager–Casimir reciprocal relations

When microscopic dynamics satisfy time-reversal symmetry under an involution reversing magnetic field $B \mapsto -B$, the Green–Kubo linear transport matrix obeys $L_{ij}(B) = \epsilon_i \epsilon_j L_{ji}(-B)$ for observables of time-reversal parities $\epsilon_i, \epsilon_j \in \{\pm 1\}$.

Consider a classical equilibrium system at inverse temperature $\beta > 0$ depending on an external magnetic field (or rotation vector) $B \in \mathbb{R}^3$, with equilibrium state $\rho_{\mathrm{eq}}^B$ and Green–Kubo transport matrix $L_{ij}(B)$ for fluxes $J_i = \dot{A}_i$ ($1 \le i, j \le m$). Suppose there is a measure-preserving phase-space time-reversal involution $\Theta$ (reversing momenta $p \mapsto -p$) that intertwines the forward dynamics at field $B$ with the backward dynamics at field $-B$ (microscopic reversibility: $\Phi_t^B \circ \Theta = \Theta \circ \Phi_{-t}^{-B}$ and $\Theta_* \rho_{\mathrm{eq}}^B = \rho_{\mathrm{eq}}^{-B}$). Assume each macroscopic state variable $A_i$ has definite time-reversal parity $\epsilon_i \in \{-1, +1\}$:

$$
A_i(\Theta z) = \epsilon_i\, A_i(z),
\qquad \text{hence} \qquad
J_i(\Theta z) = -\epsilon_i\, J_i(z).
$$

**Theorem (Onsager, 1931; Casimir, 1945).**

1. (Correlation time-reversal symmetry.) For every $t \in \mathbb{R}$ and every $1 \le i, j \le m$, stationarity and microscopic reversibility yield

$$
\langle J_i(t)\, J_j(0) \rangle_{\mathrm{eq}}^B = \epsilon_i \epsilon_j\, \langle J_j(t)\, J_i(0) \rangle_{\mathrm{eq}}^{-B}.
$$

2. (Onsager–Casimir reciprocity.) Integrating over $t \in [0, \infty)$ gives the exact reciprocal relations

$$
L_{ij}(B) = \epsilon_i \epsilon_j\, L_{ji}(-B)
\qquad \text{for all } 1 \le i, j \le m.
$$

In particular, in the absence of magnetic fields ($B = 0$) and for variables of equal parity ($\epsilon_i = \epsilon_j$, such as thermoelectric or cross-diffusion fluxes), the transport matrix is symmetric: $L_{ij} = L_{ji}$.

## Depends on

- [Green–Kubo formulas for linear transport coefficients](green-kubo-transport-coefficient-formulas.md): Green–Kubo integral representation of $L_{ij}(B)$
- [Fokker–Planck detailed balance, zero probability flux, and reversibility](fokker-planck-detailed-balance-and-reversibility.md): microscopic time-reversal symmetry / detailed balance

## Proof depends on

- [Green–Kubo formulas for linear transport coefficients](green-kubo-transport-coefficient-formulas.md): time-integral representation of $L_{ij}$
- [Fokker–Planck detailed balance, zero probability flux, and reversibility](fokker-planck-detailed-balance-and-reversibility.md): stationarity and $\Theta$-invariance of equilibrium path correlations

## Sources

- L. Onsager, "Reciprocal relations in irreversible processes. I", *Physical Review* 37 (1931), 405–426, [doi:10.1103/PhysRev.37.405](https://doi.org/10.1103/PhysRev.37.405); "II", *Physical Review* 38 (1931), 2265–2279, [doi:10.1103/PhysRev.38.2265](https://doi.org/10.1103/PhysRev.38.2265).
- H. B. G. Casimir, "On Onsager's principle of microscopic reversibility", *Reviews of Modern Physics* 17 (1945), 343–350, [doi:10.1103/RevModPhys.17.343](https://doi.org/10.1103/RevModPhys.17.343).
- S. R. de Groot and P. Mazur, *Non-Equilibrium Thermodynamics*, Dover, 1984, Chapter VII, §§1–3, [ISBN 978-0-486-64741-8](https://store.doverpublications.com/products/9780486647418).
