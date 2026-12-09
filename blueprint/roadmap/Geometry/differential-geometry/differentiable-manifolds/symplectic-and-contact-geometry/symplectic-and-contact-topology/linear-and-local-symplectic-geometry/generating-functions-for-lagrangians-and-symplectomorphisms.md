# Generating functions for Lagrangian submanifolds and symplectomorphisms

Fiber-critical loci of smooth functions on fiber bundles generate exact Lagrangian submanifolds of cotangent bundles, and every $C^1$-small symplectomorphism of a closed symplectic manifold is encoded by a closed one-form on the manifold.

Let $Q$ be a smooth $n$-manifold ($n \ge 1$) and let $\pi : E \to Q$ be a smooth fiber bundle with vertical tangent bundle $VE = \ker(d\pi)$.

1. **Fiberwise generating functions:** Let $S : E \to \mathbb R$ be smooth such that the vertical differential $d_v S : E \to V^*E$ is transverse to the zero section of $V^*E$. Then the fiber-critical set $\Sigma_S = \{e \in E : d_v S(e) = 0\}$ is a smooth $n$-manifold, and the immersion $i_S : \Sigma_S \to T^*Q$ defined by $i_S(e)(d\pi_e(v)) = dS_e(v)$ for $v \in T_e E$ is an exact Lagrangian immersion with $i_S^* \lambda_{\mathrm{can}} = d(S|_{\Sigma_S})$.
2. **$C^1$-small symplectomorphisms:** Let $(M, \omega)$ be a closed symplectic manifold. Applying Weinstein's Lagrangian neighborhood theorem to the diagonal $\Delta \subset (M \times M, (-\omega) \oplus \omega)$ identifies a $C^1$-neighborhood of $\operatorname{id}_M$ in $\operatorname{Symp}(M, \omega)$ with a $C^1$-neighborhood of $0$ in the space of closed $1$-forms on $M$. Under this identification, fixed points of $\varphi$ correspond to zeros of the associated closed $1$-form $\alpha_\varphi$, and if $\alpha_\varphi = dS$ is exact, $\varphi$ has at least as many fixed points as the critical points of $S$.

## Depends on

- [Lagrangian submanifolds and graphs of symplectomorphisms](lagrangian-submanifold.md)
- [Lagrangian and exact Lagrangian graphs of one-forms](exact-lagrangian-graphs-in-cotangent-bundles.md)
- [Weinstein's Lagrangian neighborhood theorem](weinstein-lagrangian-neighborhood-theorem.md)
- [Regular level sets are manifolds](../../../differential-topology/regular-level-sets/is-manifold.md)

## Proof depends on

- [Lagrangian submanifolds and graphs of symplectomorphisms](lagrangian-submanifold.md)
- [Lagrangian and exact Lagrangian graphs of one-forms](exact-lagrangian-graphs-in-cotangent-bundles.md)
- [Weinstein's Lagrangian neighborhood theorem](weinstein-lagrangian-neighborhood-theorem.md)
- [Regular level sets are manifolds](../../../differential-topology/regular-level-sets/is-manifold.md)

## Sources

- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press, 2017, [doi:10.1093/oso/9780198794899.001.0001](https://doi.org/10.1093/oso/9780198794899.001.0001), §9.3 (Generating functions).
- C. Viterbo, *Symplectic topology as the geometry of generating functions*, Math. Ann. 292 (1992), 685–710, [doi:10.1007/BF01444643](https://doi.org/10.1007/BF01444643).
- A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764, Springer, 2001, [doi:10.1007/978-3-540-45330-7](https://doi.org/10.1007/978-3-540-45330-7), §4.1–4.2 (Generating functions) and §9.3–9.4 ($C^1$-small symplectomorphisms).
