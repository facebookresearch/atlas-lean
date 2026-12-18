# Bach Error Bound for the Hartree-Fock Energy

For neutral atoms with nuclear charge $Z$, the Hartree-Fock energy exceeds the exact ground-state energy by at most $C Z^{5/3-\delta}$ for some $\delta > 0$, so Hartree-Fock theory is exact through the Dirac-Schwinger order $Z^{5/3}$.

For an integer $Z \ge 1$ consider the neutral atom with $N = Z$ electrons and the self-adjoint Hamiltonian, in atomic units,

$$
H_Z = \sum_{i=1}^{Z} \Big( -\frac{1}{2} \Delta_{x_i} - \frac{Z}{|x_i|} \Big) + \sum_{1 \le i < j \le Z} \frac{1}{|x_i - x_j|} \quad \text{on } \bigwedge\nolimits^Z L^2(\mathbb{R}^3 \times \lbrace \uparrow, \downarrow \rbrace).
$$

Let $E^{Q}(Z) = \inf \mathrm{spec}\, H_Z$ be the quantum ground-state energy, and let

$$
E^{HF}(Z) = \inf \big\lbrace \langle \Phi, H_Z \Phi \rangle : \Phi = \varphi_1 \wedge \cdots \wedge \varphi_Z,\ \varphi_k \in H^1(\mathbb{R}^3; \mathbb{C}^2),\ \langle \varphi_k, \varphi_l \rangle = \delta_{kl} \big\rbrace
$$

be the Hartree-Fock energy, the infimum over normalized Slater determinants of spin-orbitals in the form domain. Then there are constants $C < \infty$ and $\delta > 0$, independent of $Z$, such that for every integer $Z \ge 1$,

$$
0 \le E^{HF}(Z) - E^{Q}(Z) \le C Z^{5/3 - \delta}.
$$

## Context

The ground-state energy of a heavy neutral atom has the expansion $-c_{TF} Z^{7/3} + c_{S} Z^2 - c_{DS} Z^{5/3} + o(Z^{5/3})$ with positive constants, the Thomas-Fermi, Scott and Dirac-Schwinger terms; Bach's bound shows that the Hartree-Fock energy reproduces all three, so correlation energy is of lower order. The source also treats molecules with nuclear charges proportional to $Z$ under a nuclear-separation hypothesis.

## Depends on

None.

## Proof depends on

None.

## Expansion

The lower bound is the variational principle, since Slater determinants are admissible trial states. For the upper bound, one bounds the true energy from below by a functional of the one-particle reduced density matrix $\gamma$ of a near-ground state: a correlation estimate controls the electron repulsion from below by the direct minus exchange energy of $\gamma$, up to an error governed by $\mathrm{Tr}(\gamma - \gamma^2)$ and the kinetic energy. Lieb's variational principle identifies the infimum of the Hartree-Fock functional over $0 \le \gamma \le 1$ with $\mathrm{Tr}\, \gamma = Z$ with $E^{HF}(Z)$, and semiclassical estimates for the ground state show that its $\gamma$ is close enough to a projection to make the error $O(Z^{5/3-\delta})$. Prerequisites are self-adjointness and form domains of atomic Hamiltonians, Lieb's variational principle for generalized Hartree-Fock states, a fermionic correlation inequality, Lieb-Thirring kinetic energy bounds, and semiclassical phase-space estimates for Thomas-Fermi-type mean-field operators.

## Sources

- [V. Bach, Error bound for the Hartree-Fock energy of atoms and molecules, Commun. Math. Phys. 147 (1992) 527-548](https://doi.org/10.1007/BF02097241)
