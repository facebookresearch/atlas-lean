# Arnold conjecture for nondegenerate Hamiltonian diffeomorphisms

Every nondegenerate Hamiltonian diffeomorphism of a closed symplectic manifold has at least as many fixed points as the sum of the rational Betti numbers of the manifold.

Let $(M, \omega)$ be a closed symplectic manifold of dimension $2n$ ($n \ge 1$), and let $\phi \in \operatorname{Ham}(M, \omega)$ be a Hamiltonian diffeomorphism whose fixed points are all **nondegenerate**, meaning $\det(I - d\phi_p) \neq 0$ for every $p \in \operatorname{Fix}(\phi)$. Then the number of fixed points satisfies the homological Arnold bound

$$
\#\operatorname{Fix}(\phi) \ge \sum_{k=0}^{2n} \dim_{\mathbb Q} H_k(M; \mathbb Q).
$$

When $(M, \omega)$ is semipositive (in particular monotone, symplectically aspherical, or of dimension $2n \le 6$), the same lower bound holds over every field $\mathbb F$, including $\mathbb F = \mathbb F_2$.

Both hypotheses are essential: symplectic translations on a torus $(T^{2n}, \omega_0)$ are non-Hamiltonian symplectomorphisms with no fixed points, and when the nondegeneracy hypothesis is dropped, the projective quadric threefold carries a degenerate Hamiltonian diffeomorphism with only $3 < 4 = \sum_k b_k(Q)$ fixed points (see [A three-fixed-point Hamiltonian counterexample on a projective quadric](../quadric-threefold-arnold-counterexample.md)).

## Depends on

- [Hamiltonian isotopies and the Hamiltonian diffeomorphism group](../hamiltonian-dynamics-and-symplectic-symmetries/hamiltonian-diffeomorphism-group.md)
- [Hamiltonian Floer chain complex and invariance of Floer homology](hamiltonian-floer-chain-complex-and-homology.md)
- [Piunikhin–Salamon–Schwarz isomorphism](pss-isomorphism-and-floer-quantum-cohomology.md)
- [Morse inequalities](../../../differential-topology/morse-theory/morse-inequality.md)

## Proof depends on

- [Hamiltonian Floer chain complex and invariance of Floer homology](hamiltonian-floer-chain-complex-and-homology.md)
- [Piunikhin–Salamon–Schwarz isomorphism](pss-isomorphism-and-floer-quantum-cohomology.md)
- [Morse inequalities](../../../differential-topology/morse-theory/morse-inequality.md)

## Expansion

Separating settled regimes makes the proof modular:

- **Semipositive / monotone regime (Floer 1989; Hofer–Salamon 1995):** From $\phi = \phi_H^1$, the $1$-periodic contractible orbits of $H$ inject into $\operatorname{Fix}(\phi)$; since $CF_*(H, J; \Lambda_\omega)$ is a free $\Lambda_\omega$-module of rank $\#\mathcal P(H)$ whose homology is isomorphic via PSS to $H_*(M; \Lambda_\omega)$, rank monotonicity immediately yields the Betti-number bound:

    $$
    \#\operatorname{Fix}(\phi) \ge \#\mathcal P(H) \ge \sum_{k=0}^{2n} b_k(M; \mathbb F).
    $$

- **General closed symplectic manifolds over $\mathbb Q$ (Fukaya–Ono 1999; Liu–Tian 1998):** Upgrade the Floer differential and PSS isomorphism using Kuranishi structures or virtual moduli cycles over $\mathbb Q$.

## Sources

- A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989), 575–611, [doi:10.1007/BF01260388](https://doi.org/10.1007/BF01260388).
- K. Fukaya and K. Ono, *Arnold conjecture and Gromov–Witten invariant*, Topology 38 (1999), 933–1048, Theorem 1.1, [doi:10.1016/S0040-9383(98)00042-1](https://doi.org/10.1016/S0040-9383(98)00042-1).
- G. Liu and G. Tian, *Floer homology and Arnold conjecture*, J. Differential Geom. 49 (1998), 1–74, Theorem 1.1, [doi:10.4310/jdg/1214460936](https://doi.org/10.4310/jdg/1214460936).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §12.4 (Arnold conjecture).
