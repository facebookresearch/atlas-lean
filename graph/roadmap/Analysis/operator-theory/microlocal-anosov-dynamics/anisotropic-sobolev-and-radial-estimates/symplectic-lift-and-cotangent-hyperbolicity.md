# Symplectic lift of an Anosov flow and cotangent hyperbolicity

For a smooth Anosov flow $\varphi_t = e^{tX}$ on a closed manifold $M$, the Hamiltonian flow $e^{t H_p}$ of $p(x, \xi) = \langle \xi, X(x) \rangle$ equals the symplectic lift $\Phi_t(x, \xi) = (\varphi_t(x), (d\varphi_t(x)^{-1})^T \xi)$, and its cosphere projection has $S^*E_s^*$ as a radial source and $S^*E_u^*$ as a radial sink inside $p^{-1}(0)$.

Let $\varphi_t = e^{tX}$ be a smooth Anosov flow on a closed smooth manifold $M$ with metric $g$, contraction constants $C \ge 1$, $\theta > 0$, and dual cotangent splitting $T^*M = E_0^* \oplus E_s^* \oplus E_u^*$. Equip $T^*M$ with its canonical symplectic form $\omega$, let $p(x, \xi) = \langle \xi, X(x) \rangle$ be the principal symbol of $-i X$ with characteristic set $\Sigma_p = p^{-1}(0) \setminus 0 = (E_s^* \oplus E_u^*) \setminus 0$, and let $S^*M = (T^*M \setminus 0)/\mathbb{R}_+$ be the cosphere bundle with projection $\kappa : T^*M \setminus 0 \to S^*M$.

**Lemma (Cotangent hyperbolicity and radial source/sink dynamics).**

- **Symplectic lift:** The Hamiltonian flow of $p$ with respect to $\omega$ is global and equals

$$
\Phi_t(x, \xi) := e^{t H_p}(x, \xi) = \bigl(\varphi_t(x),\ (d\varphi_t(x)^{-1})^T \xi\bigr) \qquad (t \in \mathbb{R}).
$$

- **Exponential fiber rates:** There exists a constant $C' \ge 1$ such that for all $t \ge 0$ and $(x, \xi) \in T^*M \setminus 0$,

$$
|(d\varphi_t(x)^{-1})^T \xi|_g \le C' e^{-\theta t} |\xi|_g \quad (\xi \in E_s^*(x)), \qquad |(d\varphi_t(x)^{-1})^T \xi|_g \ge (C')^{-1} e^{\theta t} |\xi|_g \quad (\xi \in E_u^*(x)).
$$

- **Radial source and sink on $S^*M$:** Because $\Phi_t$ is $1$-homogeneous in $\xi$, it descends to a smooth flow $\widetilde{\Phi}_t$ on $S^*M$ preserving $\kappa(\Sigma_p)$ and the closed subbundles $L_+ := S^*E_s^*$ and $L_- := S^*E_u^*$. Inside $\kappa(\Sigma_p)$, $L_+$ is a **radial source** and $L_-$ is a **radial sink**: every trajectory in $\kappa(\Sigma_p) \setminus (L_+ \cup L_-)$ converges to $L_-$ as $t \to +\infty$ and to $L_+$ as $t \to -\infty$.

## Depends on

- [Anosov flow and hyperbolic cotangent splitting](../anosov-and-contact-flows/anosov-flow-and-hyperbolic-splitting.md)
- [Canonical symplectic structure on a cotangent bundle](../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/symplectic-and-contact-topology/linear-and-local-symplectic-geometry/canonical-symplectic-structure-on-cotangent-bundle.md)
- [Hamiltonian vector fields and the symplectic Poisson bracket](../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/symplectic-and-contact-topology/hamiltonian-dynamics-and-symplectic-symmetries/hamiltonian-vector-field-and-symplectic-poisson-bracket.md)

## Proof depends on

- [Anosov flow and hyperbolic cotangent splitting](../anosov-and-contact-flows/anosov-flow-and-hyperbolic-splitting.md)
- [Canonical symplectic structure on a cotangent bundle](../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/symplectic-and-contact-topology/linear-and-local-symplectic-geometry/canonical-symplectic-structure-on-cotangent-bundle.md)
- [Hamiltonian vector fields and the symplectic Poisson bracket](../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/symplectic-and-contact-topology/hamiltonian-dynamics-and-symplectic-symmetries/hamiltonian-vector-field-and-symplectic-poisson-bracket.md)

## Sources

- F. Faure and J. Sjöstrand, *Upper bound on the density of Ruelle resonances for Anosov flows*, Comm. Math. Phys. 308 (2011), no. 2, 325–364, §1.2 and Lemma 1.1, [DOI: 10.1007/s00220-011-1349-z](https://doi.org/10.1007/s00220-011-1349-z).
- S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*, Ann. Sci. Éc. Norm. Supér. (4) 49 (2016), no. 3, 543–577, §2.1 and §3.1, [DOI: 10.24033/asens.2290](https://doi.org/10.24033/asens.2290).
