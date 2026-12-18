# Atiyah–Hirzebruch torsion counterexample to the integral Hodge conjecture

There exist smooth complex projective varieties carrying torsion integral cohomology classes in $H^4(X, \mathbb{Z})_{\mathrm{tors}} \subset \mathrm{Hdg}^4(X, \mathbb{Z})$ that are not in the image of the integral cycle class map $\mathrm{CH}^2(X) \to H^4(X, \mathbb{Z})$, obstructed by differentials in the Atiyah–Hirzebruch spectral sequence.

Because every torsion class in $H^{2p}(X, \mathbb{Z})$ vanishes in $H^{2p}(X, \mathbb{C})$, all torsion classes in even degree are automatically integral Hodge classes: $H^{2p}(X, \mathbb{Z})_{\mathrm{tors}} \subseteq \mathrm{Hdg}^{2p}(X, \mathbb{Z})$.

**Theorem (Atiyah–Hirzebruch 1962, Theorem 6.6).** For every prime $p$, there exists a smooth connected complex projective variety $X$ (constructed as a quotient $X = Y / G$ of a smooth complete intersection $Y$ on which the finite group $G = (\mathbb{Z}/p\mathbb{Z})^3$ acts freely, following Serre's Godeaux–Serre approximation to $BG$) and a nonzero $p$-torsion class $\alpha \in H^4(X, \mathbb{Z})_{\mathrm{tors}} \subset \mathrm{Hdg}^4(X, \mathbb{Z})$ that does not lie in the image of the integral cycle class map

$$\mathrm{cl} : \mathrm{CH}^2(X) \longrightarrow H^4(X, \mathbb{Z}).$$

**Topological obstruction.** In the Atiyah–Hirzebruch spectral sequence $E_2^{r,s} = H^r(X, K^s(\mathrm{pt})) \Rightarrow K^{r+s}(X)$ for topological complex $K$-theory, the cycle class of any algebraic cycle in $\mathrm{CH}^k(X)$ lifts to an element of the topological filtration $F^{2k} K^0(X)$ (via Grothendieck's Riemann–Roch / coherent sheaf resolution on smooth projective varieties) and must therefore survive to $E_\infty$ (i.e., be annihilated by all higher differentials $d_r$, $r \ge 3$). On $B(\mathbb{Z}/p\mathbb{Z})^3$, the first nontrivial odd differential $d_{2p-1}$ (which is the integral Steenrod operation $\mathrm{Sq}^3_{\mathbb{Z}} = \beta \mathrm{Sq}^2$ for $p = 2$, and $\beta P^1$ for odd $p$) is nonzero on an explicit $p$-torsion class $\alpha \in H^4(BG, \mathbb{Z})$, and this obstruction pulls back non-trivially to $X$.

## Depends on

- [Integral cycle class map and Hodge classes](../algebraic-cycles-and-lefschetz/integral-cycle-class-map-and-hodge-classes.md)
- [The Hodge conjecture](statement-of-the-hodge-conjecture.md)
- [Atiyah–Hirzebruch spectral sequence](../../../Topology/algebraic-topology/spectral-sequences/atiyah-hirzebruch-spectral-sequence.md)

## Proof depends on

- [Integral cycle class map and Hodge classes](../algebraic-cycles-and-lefschetz/integral-cycle-class-map-and-hodge-classes.md)
- [The Hodge conjecture](statement-of-the-hodge-conjecture.md)
- [Atiyah–Hirzebruch spectral sequence](../../../Topology/algebraic-topology/spectral-sequences/atiyah-hirzebruch-spectral-sequence.md)
- [Lefschetz hyperplane theorem](../algebraic-cycles-and-lefschetz/lefschetz-hyperplane-theorem.md)

## Sources

- M. F. Atiyah and F. Hirzebruch, *Analytic cycles on complex manifolds*, [Topology 1 (1962), 25–45](https://doi.org/10.1016/0040-9383(62)90094-0), §6, Theorem 6.6.
- B. Totaro, *Torsion algebraic cycles and complex cobordism*, [J. Amer. Math. Soc. 10 (1997), 467–493](https://doi.org/10.1090/S0894-0347-97-00232-4), §1–§2.
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, II*](https://doi.org/10.1017/CBO9780511615177), Cambridge Studies in Advanced Mathematics 77, Cambridge University Press, 2003, §11.1.2, pp. 308–310.
