# Compatibility of forgetful and boundary clutching morphisms

Pulling back a boundary divisor of $\overline{\mathcal{M}}_{g,n}$ along the forgetful morphism $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$ splits each asymmetric separating divisor according to which component receives marking $n+1$ and lifts $\Delta_{\mathrm{irr}}$ and symmetric separating divisors to single divisors.

Let $2g - 2 + n > 0$ and let $\pi = \pi_{n+1} \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$ forget the $(n+1)$-st marking, with $\delta_{\mathrm{irr}} = [\Delta_{\mathrm{irr}}]$ and $\delta_{h,S} = [\Delta_{h,S}]$ denoting reduced boundary divisor classes. Then:

1. in $A^1(\overline{\mathcal{M}}_{g,n+1}, \mathbb{Q})$ for $g \ge 1$, $\pi^* \delta_{\mathrm{irr}} = \delta_{\mathrm{irr}}$;
2. in $A^1(\overline{\mathcal{M}}_{g,n+1}, \mathbb{Q})$ for every separating boundary class $\delta_{h,S}$ on $\overline{\mathcal{M}}_{g,n}$ (with $2h - 1 + |S| > 0$ and $2(g-h) - 1 + |S^c| > 0$), if $(h, S) \ne (g - h, S^c)$ then

$$\pi^* \delta_{h,S} = \delta_{h, S \cup \{n+1\}} + \delta_{h, S},$$

whereas in the symmetric case $(h, S) = (g - h, S^c)$ (namely $n = 0$ and $g = 2h$ even, $h \ge 1$), the two terms coincide and $\pi^* \delta_{h,\emptyset} = \delta_{h, \{1\}}$;
3. in $A^0(\overline{\mathcal{M}}_{g,n}, \mathbb{Q})$, the pushforward along $\pi$ satisfies $\pi_*(D_{i,n+1}) = [\overline{\mathcal{M}}_{g,n}]$ for every $1 \le i \le n$, while $\pi_*(D) = 0$ for every other boundary divisor $D \subset \overline{\mathcal{M}}_{g,n+1}$ (since $\pi(D)$ has codimension $1$ in $\overline{\mathcal{M}}_{g,n}$).

Moreover, the pullback of the universal curve along any clutching morphism $\xi_\Gamma$ is the nodal gluing of the universal curves over the vertex factors of $\overline{\mathcal{M}}_\Gamma$, yielding Cartesian squares governing the pullback of boundary strata.

## Depends on

- [Universal curve isomorphism and forgetful morphism $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$](universal-curve-and-forgetful-morphism.md)
- [Boundary clutching morphisms on $\overline{\mathcal{M}}_{g,n}$](boundary-clutching-morphisms.md)
- [Normal-crossings boundary divisor and dual-graph stratification](normal-crossings-boundary-stratification.md)

## Proof depends on

- [Universal curve isomorphism and forgetful morphism $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$](universal-curve-and-forgetful-morphism.md)
- [Boundary clutching morphisms on $\overline{\mathcal{M}}_{g,n}$](boundary-clutching-morphisms.md)
- [Normal-crossings boundary divisor and dual-graph stratification](normal-crossings-boundary-stratification.md)

## Sources

- E. Arbarello and M. Cornalba, *Combinatorial and algebro-geometric cohomology classes on the moduli spaces of curves*, J. Algebraic Geom. 5 (1996), §1, pp. 708–712.
- E. Arbarello, M. Cornalba, and P. A. Griffiths, *Geometry of Algebraic Curves, Volume II*, Springer, 2011, Chapter XVII, §3, Lemma 3.5, pp. 564–569, [https://doi.org/10.1007/978-3-540-69392-5](https://doi.org/10.1007/978-3-540-69392-5).
