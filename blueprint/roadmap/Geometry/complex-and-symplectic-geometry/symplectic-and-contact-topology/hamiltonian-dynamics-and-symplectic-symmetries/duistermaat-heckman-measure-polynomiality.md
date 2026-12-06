# Duistermaat–Heckman cohomology variation and polynomiality theorem

For a Hamiltonian torus action on a compact symplectic manifold, the reduced symplectic cohomology class varies linearly across each connected component of regular moment values, and the pushforward of the Liouville measure has a polynomial density there.

Let $(M, \omega, T^k, \mu)$ be a compact connected $2n$-dimensional Hamiltonian $T^k$-manifold ($n \ge 1$, $k \ge 1$) with $T^k = \mathbb R^k / (2\pi \mathbb Z)^k$, and let $U \subseteq \mathfrak t^*$ be a connected component of the open set of regular values of $\mu$ in $\mu(M)$. Assume that $T^k$ acts freely on $\mu^{-1}(U)$. Fix $\xi_0 \in U$, and identify the reduced manifolds $M_\xi = \mu^{-1}(\xi)/T^k$ smoothly with $M_{\xi_0}$ across $U$ via a connection on the principal $T^k$-bundle $\mu^{-1}(U) \to U \times M_{\xi_0}$, and let $c \in H^2(M_{\xi_0}; \mathfrak t)$ be the first Chern class of the principal $T^k$-bundle $\mu^{-1}(\xi_0) \to M_{\xi_0}$, with values in the lattice $\ker(\exp) = (2\pi\mathbb Z)^k \subset \mathfrak t$.

1. **Linear variation of cohomology class:** For every $\xi \in U$, the reduced symplectic form $\omega_\xi$ satisfies

    $$
    [\omega_\xi] = [\omega_{\xi_0}] + \langle \xi - \xi_0, c \rangle \in H^2_{\mathrm{dR}}(M_{\xi_0}; \mathbb R).
    $$

2. **Piecewise polynomiality:** Equip $\mathfrak t^*$ with the Lebesgue measure $d\xi$ normalized by the integer weight lattice $(\mathbb Z^k)^* \subset \mathfrak t^*$. On $U$, the **Duistermaat–Heckman measure** $\mu_*(\operatorname{vol}_\omega) = \mu_*(\omega^n / n!)$ is absolutely continuous with respect to $d\xi$, with density

    $$
    \mu_*(\operatorname{vol}_\omega) = (2\pi)^k \operatorname{Vol}(M_\xi, \omega_\xi)\,d\xi, \qquad \operatorname{Vol}(M_\xi, \omega_\xi) = \int_{M_\xi} \frac{\omega_\xi^{n-k}}{(n-k)!}
    $$

    (taking $\operatorname{Vol}(M_\xi, \omega_\xi) = 1$ when $n = k$, where $M_\xi$ is a point), which is a polynomial in $\xi$ of degree at most $n - k$ on $U$.

## Remarks

**The source's version.** Heckman states the theorem of the 1982 article as follows: "Let a torus $T$ act effectively on a symplectic manifold $(M,\sigma)$ in a Hamiltonian way with a proper momentum map $J : M \to \mathfrak t^*$. Let $(M_\zeta,\sigma_\zeta)$ be the reduced phase space over a general point $\zeta$ in a connected component $C$ of the set of regular values of $J$. Then $[\sigma_\xi] = [\sigma_{\xi_0}] + \langle c, \xi - \xi_0\rangle$ varies linearly with $\xi$ for $\xi, \xi_0 \in C$, with $c \in H^2(M_\zeta,\mathfrak t)$ the (common) Chern class of the principal $T$-fibration $J^{-1}(\zeta) \to M_\zeta$." (p. 241). Cannas da Silva, for a circle action, states: "The cohomology class of the reduced symplectic form $[\omega_t]$ varies linearly in $t$. More specifically, $[\omega_t] = [\omega_{\mathrm{red}}] + tc$, where $c = [-\beta] \in H^2_{\mathrm{deRham}}(M_{\mathrm{red}})$ is the first Chern class of the $S^1$-bundle $Z \to M_{\mathrm{red}}$." (Section 30.2, Theorem 30.8), with $\beta$ the curvature form of a connection on $Z \to M_{\mathrm{red}}$, $Z$ the level set $\mu^{-1}(0)$ and $t$ near $0$ (Proposition 30.7); in that lecture "we identify the Lie algebra of $S^1$ with $\mathbb R$ and implicitly use the exponential map" $t \mapsto e^{2\pi i t}$. The page differs from these in its hypotheses: it takes $M$ compact and connected and the action free on $\mu^{-1}(U)$, where Heckman asks for an effective action with a proper momentum map, and Cannas da Silva treats a circle action near a regular level; and its torus is $\mathbb R^k / (2\pi \mathbb Z)^k$.

## Depends on

- [Moser's stability theorem](../linear-and-local-symplectic-geometry/moser-stability-theorem.md)
- [Marsden–Weinstein–Meyer symplectic reduction theorem](marsden-weinstein-meyer-symplectic-reduction.md)
- [Atiyah–Guillemin–Sternberg convexity theorem](atiyah-guillemin-sternberg-convexity-theorem.md)

## Proof depends on

- [Moser's stability theorem](../linear-and-local-symplectic-geometry/moser-stability-theorem.md)
- [Marsden–Weinstein–Meyer symplectic reduction theorem](marsden-weinstein-meyer-symplectic-reduction.md)

## Sources

- J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form of the reduced phase space*, Invent. Math. 69 (1982), 259–268, Theorem 1.1, and Proposition 3.2 and Corollary 3.3, p. 266, [doi:10.1007/BF01399506](https://doi.org/10.1007/BF01399506).
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §5.5 (Duistermaat–Heckman theorem).
- A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764, Springer, 2001, [doi:10.1007/978-3-540-45330-7](https://doi.org/10.1007/978-3-540-45330-7), §30.1–30.3 (Duistermaat–Heckman measure and variation of symplectic volume); Section 30.2, Proposition 30.7 and Theorem 30.8 (variation of the cohomology class), read in the author's posted copy, <https://people.math.ethz.ch/~acannas/Papers/lsg.pdf>.
- G. Heckman, "Recollections of Hans Duistermaat", *Nieuw Archief voor Wiskunde* (5) 11 (2010), no. 4, 240–241, p. 241 (the theorem of Duistermaat and Heckman's 1982 article), <https://www.math.ru.nl/~heckman/naw5-2010-11-4-240.pdf>.
