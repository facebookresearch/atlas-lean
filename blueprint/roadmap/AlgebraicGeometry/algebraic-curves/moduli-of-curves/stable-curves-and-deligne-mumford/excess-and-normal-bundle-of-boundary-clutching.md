# Normal bundle and self-intersection of boundary clutching morphisms

For any stable graph $\Gamma \in G_{g,n}$, the normal bundle of the unramified clutching morphism $\xi_\Gamma \colon \overline{\mathcal{M}}_\Gamma \to \overline{\mathcal{M}}_{g,n}$ decomposes canonically as the direct sum over edges of the tensor products of the branch tangent lines at each node.

Let each edge $e \in E(\Gamma)$ consist of the two half-edges $\{h_e, h_e'\}$ incident to vertices $v(h_e)$ and $v(h_e')$, and let $\mathbb{L}_{h_e}, \mathbb{L}_{h_e'}$ denote the pullbacks to $\overline{\mathcal{M}}_\Gamma$ of the corresponding cotangent line bundles from the vertex factors. Then the normal bundle $\mathcal{N}_{\xi_\Gamma}$ of the regular unramified morphism $\xi_\Gamma$ is canonically isomorphic to

$$\mathcal{N}_{\xi_\Gamma} \cong \bigoplus_{e \in E(\Gamma)} \left(\mathbb{L}_{h_e}^\vee \otimes \mathbb{L}_{h_e'}^\vee\right).$$

In rational Chow $A^1(\overline{\mathcal{M}}_\Gamma, \mathbb{Q})$ for one-edge boundary clutching morphisms:

1. **Non-self-intersecting asymmetric separating clutching**: when $(h, S) \ne (g - h, S^c)$ and no stable curve of type $(g, n)$ carries two distinct nodes of type $(h, S)$ (the latter condition fails if and only if $S = \emptyset$ with $g \ge 2h$ and $(g - 2h, n) \ne (0, 0)$, or $S^c = \emptyset$ with $g \ge 2(g - h)$ and $(2h - g, n) \ne (0, 0)$), the fibre product of $\xi_{h,S}$ with itself reduces to the diagonal, so the self-intersection formula holds without excess terms:

$$\xi_{h,S}^* (\xi_{h,S})_*(1) = c_1(\mathcal{N}_{\xi_{h,S}}) = -\psi_\star - \psi_\bullet;$$

2. **Self-intersecting or symmetric clutching** ($\xi_{\mathrm{irr}}$, symmetric $\xi_{g/2, \emptyset}$ when $n = 0$ and $g$ is even, and any separating $\xi_{h,S}$ admitting curves with two nodes of type $(h, S)$, such as $(g, n) = (3, 0)$ with $(h, S) = (1, \emptyset)$): the excess-intersection pullback $\xi^* \xi_*(1)$ equals the normal-bundle term $c_1(\mathcal{N}_\xi) = -\psi_h - \psi_{h'}$ (counted with multiplicity $|\operatorname{Aut}(\Gamma)|$, namely $2$ for $\xi_{\mathrm{irr}}$ and symmetric $\xi_{g/2,\emptyset}$, and $1$ otherwise) plus the transverse boundary pushforwards from two-edge strata whose two nodes each have the same topological type (for instance, $\xi_{1,\emptyset}^* (\xi_{1,\emptyset})_*(1) = -\psi_\star - \psi_\bullet + \operatorname{pr}_2^* \delta_{1,\emptyset}$ on $\overline{\mathcal{M}}_{1,1} \times \overline{\mathcal{M}}_{2,1}$; Graber–Pandharipande 2003, Appendix A).

## Depends on

- [Boundary clutching morphisms on $\overline{\mathcal{M}}_{g,n}$](boundary-clutching-morphisms.md)
- [Cotangent line bundles $\mathbb{L}_i$ on $\overline{\mathcal{M}}_{g,n}$](cotangent-line-bundles-on-mbar-gn.md)

## Proof depends on

- [Deformation theory and dimension $3g - 3 + n$ of $\overline{\mathcal{M}}_{g,n}$](deformation-theory-and-virtual-dimension-of-mbar-gn.md)
- [Normal-crossings boundary divisor and dual-graph stratification](normal-crossings-boundary-stratification.md)
- [Boundary clutching morphisms on $\overline{\mathcal{M}}_{g,n}$](boundary-clutching-morphisms.md)
- [Cotangent line bundles $\mathbb{L}_i$ on $\overline{\mathcal{M}}_{g,n}$](cotangent-line-bundles-on-mbar-gn.md)

## Sources

- E. Arbarello, M. Cornalba, and P. A. Griffiths, *Geometry of Algebraic Curves, Volume II*, Springer, 2011, Chapter XIII, §3, Proposition 3.12, pp. 364–367, [https://doi.org/10.1007/978-3-540-69392-5](https://doi.org/10.1007/978-3-540-69392-5).
- T. Graber and R. Pandharipande, *Constructions of nontautological classes on moduli spaces of curves*, Michigan Math. J. 51 (2003), Appendix A, pp. 107–110, [https://doi.org/10.1307/mmj/1049832895](https://doi.org/10.1307/mmj/1049832895).
