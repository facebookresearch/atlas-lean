# Generalized Brillouin Theorem for MCSCF

A multiconfiguration wave function is stationary under all orbital rotations exactly when the expectation value of the commutator of the Hamiltonian with every orbital-rotation generator vanishes.

Let $\phi_1,\dots,\phi_M$ be real orthonormal spatial orbitals, let $E_{pq} = \sum_{\sigma \in \{\alpha,\beta\}} a_{p\sigma}^\dagger a_{q\sigma}$ be the spin-summed excitation operators, and let $H$ be a real spin-free Hermitian Hamiltonian with at most two-body terms acting on the $N$-electron space. Let $\Psi$ be a normalized $N$-electron state. For a real antisymmetric $M \times M$ matrix $\kappa$ put $\hat{\kappa} = \sum_{p > q} \kappa_{pq} (E_{pq} - E_{qp})$, which is anti-Hermitian, and define the orbital-rotated state $\Psi(\kappa) = \exp(-\hat{\kappa}) \Psi$ and the energy $E(\kappa) = \langle \Psi(\kappa) | H | \Psi(\kappa) \rangle$.

**Theorem.** For every pair $p > q$,

$$
\frac{\partial E}{\partial \kappa_{pq}}(0) = -\langle \Psi | [H, E_{pq} - E_{qp}] | \Psi \rangle = -2 \, \mathrm{Re} \langle \Psi | H (E_{pq} - E_{qp}) | \Psi \rangle .
$$

Hence $\kappa = 0$ is a stationary point of $E$ if and only if $\langle \Psi | [H, E_{pq} - E_{qp}] | \Psi \rangle = 0$ for all $p, q$, and for real $\Psi$ this is equivalent to $\langle \Psi | H | (E_{pq} - E_{qp}) \Psi \rangle = 0$ for all $p,q$. If $\Psi = \sum_K c_K \Phi_K$ is a linear combination of configuration state functions $\Phi_K$ in these orbitals with real unit coefficient vector $c$, then $(c, \kappa = 0)$ is a stationary point of the MCSCF energy $(c, \kappa) \mapsto \langle \exp(-\hat{\kappa}) \Psi_c | H | \exp(-\hat{\kappa}) \Psi_c \rangle$ on the unit sphere times the antisymmetric matrices if and only if both the orbital conditions above hold and $\sum_L \langle \Phi_K | H | \Phi_L \rangle c_L = \mathcal{E} c_K$ for all $K$, with $\mathcal{E} = \langle \Psi | H | \Psi \rangle$. When $\Psi$ is a single closed-shell determinant with occupied orbitals $i$ and virtual orbitals $a$, the nontrivial orbital conditions reduce to Brillouin's theorem $\langle \Psi | H | E_{ai} \Psi \rangle = 0$, since rotations within the occupied or within the virtual orbitals leave the determinant unchanged up to a phase.

## Context

This is the stationarity condition solved by every MCSCF and CASSCF optimizer, and it identifies the orbital gradient with matrix elements between the reference and singly excited functions. It is the multiconfigurational analogue of the Hartree-Fock condition.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $\hat{\kappa}^\dagger = -\hat{\kappa}$, one has $E(\kappa) = \langle \Psi | e^{\hat{\kappa}} H e^{-\hat{\kappa}} | \Psi \rangle$, whose first-order term is $\langle \Psi | [\hat{\kappa}, H] | \Psi \rangle$; reading off the coefficient of $\kappa_{pq}$ gives the formula. For an anti-Hermitian $X$ and Hermitian $H$, $\langle X H \rangle = -\overline{\langle H X \rangle}$, giving the real-part form. The CI condition is the Lagrange condition for the Rayleigh quotient on the unit sphere, and the product structure of the parameter space makes the joint stationarity the conjunction of the two conditions. A fully rigorous proof needs the second-quantized excitation operators with their commutation relations, the exponential map from antisymmetric matrices onto a neighborhood of the identity in the orbital rotation group together with its induced unitary action on $N$-electron space, and Lagrange multipliers on the sphere.

## Sources

- [B. Levy and G. Berthier, Generalized Brillouin theorem for multiconfigurational SCF theories, Int. J. Quantum Chem. 2 (1968) 307-319](https://doi.org/10.1002/qua.560020211)
