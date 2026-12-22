# Local Torelli theorem for K3 surfaces

For any complex K3 surface $X$, the local deformation space is smooth of dimension $20$, and the local period map sending a small deformation to the line $H^{2,0}(X_t) \subset \Lambda_{\mathrm{K3}} \otimes \mathbb{C}$ is a local biholomorphism onto the $20$-dimensional period quadric.

Let $X$ be a complex **K3 surface**, meaning a compact connected complex manifold of complex dimension $2$ with trivial canonical bundle $K_X = \Omega^2_X \cong \mathcal{O}_X$ and $H^1(X, \mathcal{O}_X) = 0$. Every K3 surface is Kähler (Siu 1983), its Betti numbers are $(b_0, b_1, b_2, b_3, b_4) = (1, 0, 22, 0, 1)$, its Hodge diamond has $h^{2,0} = h^{0,2} = 1$ and $h^{1,1} = 20$, and $H^2(X, \mathbb{Z})$ with the cup-product pairing is isometric to the unimodular even lattice $\Lambda_{\mathrm{K3}} = U^{\oplus 3} \oplus E_8(-1)^{\oplus 2}$ of rank $22$ and signature $(3, 19)$.

Fix a marking $\phi : H^2(X, \mathbb{Z}) \xrightarrow{\sim} \Lambda_{\mathrm{K3}}$ and define the unpolarized **K3 period domain**

$$\Omega = \bigl\{[\sigma] \in \mathbb{P}(\Lambda_{\mathrm{K3}} \otimes_{\mathbb{Z}} \mathbb{C}) : (\sigma, \sigma) = 0 \text{ and } (\sigma, \bar\sigma) > 0\bigr\},$$

which is an open subset of a smooth $20$-dimensional quadric hypersurface in $\mathbb{P}^{21}$. Then:

1. **Unobstructedness.** Because $H^0(X, T_X) = 0$ and $H^2(X, T_X) \cong H^0(X, \Omega^1_X)^* = 0$ (by Serre duality and $K_X \cong \mathcal{O}_X$), the Kuranishi deformation space $\operatorname{Def}(X)$ is smooth of dimension $\dim_{\mathbb{C}} H^1(X, T_X) = h^{1,1}(X) = 20$.
2. **Local Torelli theorem.** Choosing a nowhere-vanishing holomorphic $2$-form $\sigma_0 \in H^0(X, \Omega^2_X)$ induces an isomorphism $T_X \xrightarrow{\sim} \Omega^1_X$ via contraction, hence an isomorphism $H^1(X, T_X) \xrightarrow{\sim} H^1(X, \Omega^1_X) = H^{1,1}(X) \cong \operatorname{Hom}(H^{2,0}(X), H^{1,1}(X)) = T_{[\phi(\sigma_0)]}\Omega$. By the Kodaira–Spencer identification of the differential of the period map, the local period map $\mathcal{P} : \operatorname{Def}(X) \to \Omega$ has bijective differential at $0$ and is therefore a local biholomorphism.

## Depends on

- [Period map and Griffiths infinitesimal period relation](period-map-and-infinitesimal-period-relation.md)
- [Griffiths transversality for geometric variations of Hodge structure](griffiths-transversality-for-geometric-vhs.md)
- [Integral cup-product lattice of a K3 surface](../k3-surfaces-hyperkahler-manifolds-and-kahler-cones/k3-integral-lattice/integral-k3-cup-lattice.md)

## Proof depends on

- [Period map and Griffiths infinitesimal period relation](period-map-and-infinitesimal-period-relation.md)
- [Griffiths transversality for geometric variations of Hodge structure](griffiths-transversality-for-geometric-vhs.md)
- [Integral cup-product lattice of a K3 surface](../k3-surfaces-hyperkahler-manifolds-and-kahler-cones/k3-integral-lattice/integral-k3-cup-lattice.md)
- [Hermitian Laplacians and the Dolbeault Hodge theorem](../kahler-hodge-theory/hermitian-laplacians-and-dolbeault-hodge-theorem.md)

## Sources

- D. Huybrechts, [*Lectures on K3 Surfaces*](https://doi.org/10.1017/CBO9781316594193), Cambridge Studies in Advanced Mathematics 158, Cambridge University Press, 2016, Ch. 6, §2, Proposition 6.2.8.
- W. P. Barth, K. Hulek, C. A. M. Peters, and A. Van de Ven, [*Compact Complex Surfaces*](https://doi.org/10.1007/978-3-642-57739-0), 2nd ed., Ergebnisse der Mathematik 4, Springer, 2004, Ch. VIII, §7, Theorem 7.3.
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §10.2.2, pp. 253–254.
