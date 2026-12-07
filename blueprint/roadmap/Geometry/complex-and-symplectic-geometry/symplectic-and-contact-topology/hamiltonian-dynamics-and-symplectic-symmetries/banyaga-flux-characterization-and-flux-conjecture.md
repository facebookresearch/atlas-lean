# Banyaga's flux characterization and Ono's flux conjecture theorem

On a closed symplectic manifold, a symplectic isotopy is homotopic rel endpoints to a Hamiltonian isotopy if and only if its flux vanishes, and the flux group is always discrete so that $\operatorname{Ham}(M, \omega)$ is $C^1$-closed in $\operatorname{Symp}_0(M, \omega)$.

Let $(M, \omega)$ be a closed symplectic manifold of dimension $2n$ ($n \ge 1$).

1. **Banyaga's isotopy characterization (1978):** A symplectic isotopy $\{\psi_t\}_{t \in [0, 1]}$ starting at $\operatorname{id}_M$ is homotopic through symplectic isotopies with fixed endpoints to a Hamiltonian isotopy if and only if its flux vanishes:

    $$
    \widetilde{\operatorname{Flux}}(\{\psi_t\}) = 0 \in H^1_{\mathrm{dR}}(M; \mathbb R).
    $$

    Consequently, $\operatorname{Ham}(M, \omega) = \ker(\operatorname{Flux})$.
2. **Ono's flux conjecture theorem (2006):** The flux group $\Gamma_\omega \subset H^1_{\mathrm{dR}}(M; \mathbb R)$ is a discrete subgroup of $H^1_{\mathrm{dR}}(M; \mathbb R)$. Equivalently, $\operatorname{Ham}(M, \omega)$ is closed in $\operatorname{Symp}_0(M, \omega)$ with respect to the $C^1$-topology.

## Depends on

- [Moser's stability theorem](../linear-and-local-symplectic-geometry/moser-stability-theorem.md)
- [Hamiltonian isotopies and the Hamiltonian diffeomorphism group](hamiltonian-diffeomorphism-group.md)
- [The Flux homomorphism and the flux group](flux-homomorphism-and-flux-group.md)

## Proof depends on

- [Moser's stability theorem](../linear-and-local-symplectic-geometry/moser-stability-theorem.md)
- [The Flux homomorphism and the flux group](flux-homomorphism-and-flux-group.md)

## Expansion

Separate this umbrella theorem into two layers:

- **Part 1 (elementary isotopy deformation):** Given $\widetilde{\operatorname{Flux}}(\{\psi_t\}) = 0$, deform $\{\psi_t\}$ rel endpoints by composing with an explicit loop of symplectic isotopies using Hodge decomposition / exact $1$-forms and Moser-type isotopy cancellation (McDuff–Salamon, §10.2).
- **Part 2 (discreteness of $\Gamma_\omega$, Ono 2006):** Establish the $C^1$-smallness equivalence with discreteness of $\Gamma_\omega$, then construct Floer–Novikov cohomology for symplectic isotopies and prove that a sufficiently $C^1$-small symplectic loop with nonzero flux produces a contradiction with the nonvanishing of Floer–Novikov homology (using virtual perturbation / Kuranishi structures in the non-semipositive case).

## Sources

- A. Banyaga, *Sur la structure du groupe des difféomorphismes qui préservent une forme symplectique*, Comment. Math. Helv. 53 (1978), 174–227, Proposition II.3.2, [doi:10.1007/BF02566074](https://doi.org/10.1007/BF02566074).
- K. Ono, *Floer–Novikov cohomology and the flux conjecture*, Geom. Funct. Anal. 16 (2006), 981–1020, Theorem 1.1, [doi:10.1007/s00039-006-0575-6](https://doi.org/10.1007/s00039-006-0575-6).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §10.2 (Characterization of Hamiltonian isotopies and the Flux conjecture).
