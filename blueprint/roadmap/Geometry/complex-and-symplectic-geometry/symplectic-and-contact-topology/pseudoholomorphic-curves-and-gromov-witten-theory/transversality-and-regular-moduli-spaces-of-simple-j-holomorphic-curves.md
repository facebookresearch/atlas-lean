# Transversality and regular moduli spaces of simple $J$-holomorphic curves

For a generic compatible almost complex structure on a symplectic manifold, the moduli space of simple $J$-holomorphic spheres in a given homology class is a smooth oriented manifold of its expected Riemann–Roch dimension.

Let $(M, \omega)$ be a $2n$-dimensional symplectic manifold ($n \ge 1$) and fix $A \in H_2(M; \mathbb Z)$. A nonconstant $J$-holomorphic sphere $u : \mathbb C P^1 \to M$ is **simple** if it does not factor as $u = v \circ \phi$ through a holomorphic branched covering $\phi : \mathbb C P^1 \to \mathbb C P^1$ of degree $d \ge 2$; equivalently, $u$ has an **injective point** $z \in \mathbb C P^1$ with $du(z) \neq 0$ and $u^{-1}(u(z)) = \{z\}$.

1. **Universal regularity:** On the space of $C^\ell$ ($\ell \ge 2$) $\omega$-compatible almost complex structures $\mathcal J^\ell(M, \omega)$, the universal moduli space $\mathcal M^*(A; \mathcal J^\ell)$ of pairs $(u, J)$ with $u$ a simple $J$-holomorphic sphere in class $A$ is a $C^{\ell - 1}$ Banach manifold.

2. **Generic transversality:** By the Sard–Smale theorem applied to the projection $\mathcal M^*(A; \mathcal J^\ell) \to \mathcal J^\ell(M, \omega)$ and Taubes's exhaustion argument, there exists a comeager (dense $G_\delta$) subset $\mathcal J_{\mathrm{reg}}(M, \omega) \subset \mathcal J(M, \omega)$ of smooth $\omega$-compatible almost complex structures such that for every $J \in \mathcal J_{\mathrm{reg}}(M, \omega)$, the linearized operator $D_u$ is surjective at every simple $J$-holomorphic sphere $u$ in class $A$. Consequently, the unparametrized moduli space $\mathcal M^*(A; J) / \operatorname{PSL}(2, \mathbb C)$ is a smooth oriented manifold of real dimension

    $$
    \dim_{\mathbb R}\bigl(\mathcal M^*(A; J) / \operatorname{PSL}(2, \mathbb C)\bigr) = 2n + 2\langle c_1(M, \omega), A \rangle - 6.
    $$

## Depends on

- [Global tame and compatible almost complex structures on symplectic manifolds](tame-and-compatible-almost-complex-structures-on-manifolds.md)
- [Linearized Cauchy–Riemann operator and Riemann–Roch index formula](linearized-cauchy-riemann-operator-and-riemann-roch.md)

## Proof depends on

- [Linearized Cauchy–Riemann operator and Riemann–Roch index formula](linearized-cauchy-riemann-operator-and-riemann-roch.md)
- [Critical values of a map to Euclidean space](../../../differential-topology/sard-s-theorem/critical-values.md)
- [Approximation by maps having zero as a regular value](../../../differential-topology/thom-transversality-theorem/thom-transversality-uniform-approx-regul.md)

## Expansion

Expanding this node needs:

- The Sard–Smale theorem for Fredholm maps between Banach manifolds (McDuff–Salamon, *J-holomorphic Curves and Symplectic Topology*, Appendix A.5), which no page states yet.
- The Banach-manifold structure of the universal moduli space in item 1.

## Sources

- D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium Publications 52, American Mathematical Society, 2012, [doi:10.1090/coll/052](https://doi.org/10.1090/coll/052), Chapter 3, Theorem 3.1.5 and §3.2 (Transversality for simple $J$-holomorphic spheres).
