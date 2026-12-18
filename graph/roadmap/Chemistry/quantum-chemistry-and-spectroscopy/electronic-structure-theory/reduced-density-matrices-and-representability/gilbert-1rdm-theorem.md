# Gilbert One-Body Density Matrix Theorem

For Hamiltonians with a fixed two-body interaction and an arbitrary nonlocal one-body potential, a nondegenerate ground state is uniquely determined by its one-particle reduced density matrix, and the ground-state energy is the minimum of a universal functional of that matrix plus a linear term.

Let $r \ge N \ge 2$ be integers and let $a_1, \dots, a_r$ be annihilation operators on the fermionic Fock space over $\mathbb{C}^r$ obeying the canonical anticommutation relations. Fix a Hermitian two-body operator $W = \frac{1}{2} \sum_{i,j,k,l} v_{ijkl} a_i^{\dagger} a_j^{\dagger} a_l a_k$ with $v_{klij} = \overline{v_{ijkl}}$, and for each Hermitian $r \times r$ matrix $h$ (kinetic energy plus a nonlocal external potential) let

$$
H(h) = \sum_{i,j} h_{ij} a_i^{\dagger} a_j + W \quad \text{on } \bigwedge\nolimits^N \mathbb{C}^r, \qquad E_0(h) = \min \mathrm{spec}\, H(h).
$$

For normalized $\Phi \in \bigwedge^N \mathbb{C}^r$ let $\gamma_{\Phi}$ be the matrix with entries $(\gamma_{\Phi})_{ij} = \langle \Phi, a_i^{\dagger} a_j \Phi \rangle$, and let $\mathcal{G}_N$ be the set of all such matrices (pure-state N-representable one-particle matrices). Then:

(a) (uniqueness) if $E_0(h)$ and $E_0(h')$ are simple eigenvalues of $H(h)$ and $H(h')$ with normalized eigenvectors $\Psi$ and $\Psi'$, and $\gamma_{\Psi} = \gamma_{\Psi'}$, then $\Psi' = e^{i\theta} \Psi$ for some $\theta \in \mathbb{R}$; hence every ground-state expectation value is a function of the ground-state one-particle matrix;

(b) (variational principle) with the universal functional $F(\gamma) = \min \lbrace \langle \Phi, W \Phi \rangle : \lVert \Phi \rVert = 1, \gamma_{\Phi} = \gamma \rbrace$ on $\mathcal{G}_N$,

$$
E_0(h) = \min_{\gamma \in \mathcal{G}_N} \Big( \sum_{i,j} h_{ij} \gamma_{ij} + F(\gamma) \Big),
$$

and the minimum is attained at $\gamma_{\Psi}$ for every ground state $\Psi$ of $H(h)$.

The one-body matrix $h$ itself is in general not determined by the ground-state one-particle matrix.

## Context

Gilbert's theorem extends the Hohenberg-Kohn theorem to nonlocal potentials, with the one-particle reduced density matrix in place of the electron density. It is the foundation of reduced density matrix functional theory and of natural-orbital functionals, where the kinetic energy is an exact linear functional of the variable.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $\langle \Phi, H(h) \Phi \rangle = \sum h_{ij} (\gamma_{\Phi})_{ij} + \langle \Phi, W \Phi \rangle$, suppose $\gamma_{\Psi} = \gamma_{\Psi'}$ while $\Psi'$ is not a multiple of $\Psi$. Simplicity gives the strict inequalities $E_0(h) < \langle \Psi', H(h) \Psi' \rangle = E_0(h') + \sum (h - h')_{ij} (\gamma_{\Psi})_{ij}$ and the same with $h$ and $h'$ exchanged, and adding them yields a contradiction, which proves (a). For (b), the constrained-search minimum exists because the fiber of a given $\gamma$ is a compact subset of the unit sphere, and splitting the Rayleigh-Ritz minimum over the fibers gives the formula. Prerequisites are the CAR algebra, the Rayleigh-Ritz principle with its strict equality case for simple eigenvalues, compactness of the unit sphere and continuity of $\Phi \mapsto \gamma_{\Phi}$, and the Levy-type constrained-search argument.

## Sources

- [T. L. Gilbert, Hohenberg-Kohn theorem for nonlocal external potentials, Phys. Rev. B 12 (1975) 2111-2120](https://doi.org/10.1103/PhysRevB.12.2111)
