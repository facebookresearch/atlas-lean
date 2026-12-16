# Normal-crossings boundary divisor and dual-graph stratification

The boundary $\partial \overline{\mathcal{M}}_{g,n} = \overline{\mathcal{M}}_{g,n} \setminus \mathcal{M}_{g,n}$ is a divisor with normal crossings whose strata are indexed bijectively by isomorphism classes of stable graphs $\Gamma \in G_{g,n}$ of codimension $|E(\Gamma)|$.

For each stable graph $\Gamma \in G_{g,n}$, let $\mathcal{S}_\Gamma \subset \overline{\mathcal{M}}_{g,n}$ denote the locally closed substack parametrizing stable curves whose dual graph is isomorphic to $\Gamma$, and let $\overline{\mathcal{S}}_\Gamma$ be its closure. Then:

1. $\partial \overline{\mathcal{M}}_{g,n}$ is a normal crossings divisor relative to $\operatorname{Spec} \mathbb{Z}$ whose irreducible components are the images $\Delta_{\mathrm{irr}}$ of $\xi_{\mathrm{irr}}$ (for $g \ge 1$) and $\Delta_{h,S} = \Delta_{g-h, S^c}$ of $\xi_{h,S}$ (counted once per unordered pair $\{(h, S), (g-h, S^c)\}$);
2. each stratum $\mathcal{S}_\Gamma$ is smooth, locally closed, irreducible, and of codimension $|E(\Gamma)|$ in $\overline{\mathcal{M}}_{g,n}$, with pure dimension $\dim \mathcal{S}_\Gamma = \dim \overline{\mathcal{M}}_\Gamma = 3g - 3 + n - |E(\Gamma)| = \sum_{x \in V(\Gamma)} (3g(x) - 3 + n(x))$ (where the $0$-dimensional strata correspond to trivalent genus-$0$ vertex graphs with $|E| = 3g - 3 + n$);
3. $\mathcal{S}_{\Gamma'} \subseteq \overline{\mathcal{S}}_\Gamma$ if and only if $\Gamma$ is obtained from $\Gamma'$ by contracting a subset of edges (merging vertex genera along loops and contracted edges);
4. the clutching morphism $\xi_\Gamma \colon \overline{\mathcal{M}}_\Gamma \to \overline{\mathcal{S}}_\Gamma$ is finite, unramified, and generically of stack degree $|\operatorname{Aut}(\Gamma)|$ (in particular, degree $2$ for $\xi_{\mathrm{irr}}$, degree $2$ for $\xi_{g/2, \emptyset}$ when $n = 0$ and $g$ is even, and degree $1$ for all other separating divisors).

## Depends on

- [Dual graph assignment and finiteness of stable graphs of type $(g, n)$](dual-graph-finiteness-and-bounds.md)
- [Boundary clutching morphisms on $\overline{\mathcal{M}}_{g,n}$](boundary-clutching-morphisms.md)

## Proof depends on

- [Dual graph assignment and finiteness of stable graphs of type $(g, n)$](dual-graph-finiteness-and-bounds.md)
- [Deformation theory and dimension $3g - 3 + n$ of $\overline{\mathcal{M}}_{g,n}$](deformation-theory-and-virtual-dimension-of-mbar-gn.md)
- [Boundary clutching morphisms on $\overline{\mathcal{M}}_{g,n}$](boundary-clutching-morphisms.md)

## Sources

- P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*, Publ. Math. IHÉS 36 (1969), §5, Theorem 5.2, pp. 106–109, [https://doi.org/10.1007/BF02684599](https://doi.org/10.1007/BF02684599).
- F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks $M_{g,n}$*, Math. Scand. 52 (1983), §3, Theorem 3.8, pp. 195–198, [https://doi.org/10.7146/math.scand.a-12001](https://doi.org/10.7146/math.scand.a-12001).
- E. Arbarello, M. Cornalba, and P. A. Griffiths, *Geometry of Algebraic Curves, Volume II*, Springer, 2011, Chapter XII, §10, Theorem 10.11, pp. 301–305, [https://doi.org/10.1007/978-3-540-69392-5](https://doi.org/10.1007/978-3-540-69392-5).
