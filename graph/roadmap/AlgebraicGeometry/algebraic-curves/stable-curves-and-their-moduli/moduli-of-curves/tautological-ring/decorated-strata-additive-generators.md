# Additive generation of $R^*(\overline{\mathcal{M}}_{g,n})$ by decorated boundary strata

The tautological ring $R^*(\overline{\mathcal{M}}_{g,n})$ is spanned as a finite-dimensional $\mathbb{Q}$-vector space by pushforwards $(\xi_\Gamma)_*(\theta)$ of monomials in $\kappa$- and $\psi$-classes over stable graphs $\Gamma \in G_{g,n}$, and is automatically closed under pullback along forgetful and clutching morphisms.

For each stable graph $\Gamma \in G_{g,n}$, a **decoration** $\theta$ on $\Gamma$ assigns a monomial $\prod_{a \ge 1} \kappa_a^{m_{x,a}}$ to each vertex $x \in V(\Gamma)$ and a power $\psi_h^{d_h}$ to each half-edge $h \in H(\Gamma)$ such that on every vertex $x$ the total codimension $\sum_a a m_{x,a} + \sum_{v(h)=x} d_h$ is at most $3g(x) - 3 + n(x)$. Let $\mathcal{S}^*_{g,n}$ be the finite-dimensional graded $\mathbb{Q}$-vector space of formal $\mathbb{Q}$-linear combinations of isomorphism classes of pairs $(\Gamma, \theta)$ (the **strata algebra**), with graded product defined by excess-intersection summation over $\Gamma$-structures and normal-bundle classes $-\psi_h - \psi_{h'}$ on common edges. Then:

1. every $\psi_i$ and every $\kappa_a$ lies in $R^*(\overline{\mathcal{M}}_{g,n})$ (since $\psi_i = -\pi_*(D_{i,n+1}^2)$ and $\kappa_a = \pi_*(\psi_{n+1}^{a+1})$);
2. the canonical linear map $\mathcal{S}^*_{g,n} \to A^*(\overline{\mathcal{M}}_{g,n}, \mathbb{Q})$ sending $[\Gamma, \theta] \mapsto (\xi_\Gamma)_*(\theta)$ is a graded $\mathbb{Q}$-algebra homomorphism whose image is precisely $R^*(\overline{\mathcal{M}}_{g,n})$;
3. the system $\{R^*(\overline{\mathcal{M}}_{g,n})\}$ is closed under $\pi^*$ and $\xi_\Gamma^*$ for all forgetful and clutching morphisms.

## Depends on

- [The tautological ring $R^*(\overline{\mathcal{M}}_{g,n})$](tautological-ring-of-mbar-gn.md)
- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)
- [Arbarello–Cornalba and Mumford $\kappa$-classes on $\overline{\mathcal{M}}_{g,n}$](kappa-classes-on-mbar-gn.md)
- [Normal bundle and self-intersection of boundary clutching morphisms](../stable-curves-and-deligne-mumford/excess-and-normal-bundle-of-boundary-clutching.md)
- [Weighted Graph Class](../../../../enumerative-geometry/relative-maps-and-degenerations/pixton-chow-operators/weighted-graph-class.md)

## Proof depends on

- [The tautological ring $R^*(\overline{\mathcal{M}}_{g,n})$](tautological-ring-of-mbar-gn.md)
- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)
- [Arbarello–Cornalba and Mumford $\kappa$-classes on $\overline{\mathcal{M}}_{g,n}$](kappa-classes-on-mbar-gn.md)
- [Normal bundle and self-intersection of boundary clutching morphisms](../stable-curves-and-deligne-mumford/excess-and-normal-bundle-of-boundary-clutching.md)
- [Compatibility of forgetful and boundary clutching morphisms](../stable-curves-and-deligne-mumford/stabilization-and-gluing-compatibility-for-forgetful-maps.md)
- [Weighted Graph Class](../../../../enumerative-geometry/relative-maps-and-degenerations/pixton-chow-operators/weighted-graph-class.md)

## Sources

- T. Graber and R. Pandharipande, *Constructions of nontautological classes on moduli spaces of curves*, Michigan Math. J. 51 (2003), Appendix A, Proposition 11, pp. 106–110, [https://doi.org/10.1307/mmj/1049832895](https://doi.org/10.1307/mmj/1049832895).
- R. Pandharipande, A. Pixton, and D. Zvonkine, *Relations on $\overline{\mathcal{M}}_{g,n}$ via $3$-spin structures*, J. Amer. Math. Soc. 28 (2015), §0.2–§0.3, pp. 281–286, [https://doi.org/10.1090/S0894-0347-2014-00808-0](https://doi.org/10.1090/S0894-0347-2014-00808-0).
