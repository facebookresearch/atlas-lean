# The Hodge conjecture

The Hodge conjecture asserts that on every smooth complex projective variety $X$, every rational Hodge class in $H^{2p}(X, \mathbb{Q}) \cap H^{p,p}(X)$ is a rational linear combination of cohomology classes of codimension-$p$ algebraic subvarieties of $X$.

Let $X$ be a smooth connected complex projective variety of complex dimension $n \ge 0$, and let $0 \le p \le n$. Recall the rational cycle class map $\mathrm{cl}_{\mathbb{Q}} : \mathrm{CH}^p(X) \otimes_{\mathbb{Z}} \mathbb{Q} \to \mathrm{Hdg}^{2p}(X, \mathbb{Q}) = H^{2p}(X, \mathbb{Q}) \cap H^{p,p}(X)$.

**Hodge Conjecture (Hodge 1950; Deligne 2000).** For every smooth connected complex projective variety $X$ and every integer $0 \le p \le \dim X$, the rational cycle class map

$$\mathrm{cl}_{\mathbb{Q}} : \mathrm{CH}^p(X) \otimes_{\mathbb{Z}} \mathbb{Q} \longrightarrow \mathrm{Hdg}^{2p}(X, \mathbb{Q}) = H^{2p}(X, \mathbb{Q}) \cap H^{p,p}(X)$$

is surjective.

**Direct codimensions and essential hypotheses.**

- **Trivial cases ($p = 0, n$):** $\mathrm{Hdg}^0(X, \mathbb{Q}) = \mathbb{Q} \cdot [X]$ and $\mathrm{Hdg}^{2n}(X, \mathbb{Q}) = \mathbb{Q} \cdot [\mathrm{pt}]$.
- **Divisors ($p = 1$):** holds unconditionally (even integrally) by the Lefschetz $(1,1)$ theorem.
- **Curves ($p = n - 1$):** follows from $p = 1$ and the Hard Lefschetz isomorphism $L^{n-2} : H^2(X, \mathbb{Q}) \xrightarrow{\sim} H^{2n-2}(X, \mathbb{Q})$ (which preserves algebraic classes because $L$ is intersection with a hyperplane section). Thus the conjecture holds for all smooth projective varieties of dimension $n \le 3$; the first case these arguments leave is $n = 4$, $p = 2$.
- **Necessity of rational coefficients and projectivity:** the integral version $\mathrm{CH}^p(X) \to \mathrm{Hdg}^{2p}(X, \mathbb{Z})$ fails in general (Atiyah–Hirzebruch for torsion classes, Kollár for non-torsion classes), and the Kähler version for non-projective compact Kähler manifolds fails even rationally (Voisin).

## Depends on

- [Integral cycle class map and Hodge classes](../algebraic-cycles-and-lefschetz/integral-cycle-class-map-and-hodge-classes.md)
- [Lefschetz $(1,1)$ theorem](../algebraic-cycles-and-lefschetz/lefschetz-one-one-theorem.md)
- [Hard Lefschetz theorem for compact Kähler manifolds](../kahler-hodge-theory/hard-lefschetz-theorem-for-kahler-manifolds.md)

## Proof depends on

- [Integral cycle class map and Hodge classes](../algebraic-cycles-and-lefschetz/integral-cycle-class-map-and-hodge-classes.md)
- [Lefschetz $(1,1)$ theorem](../algebraic-cycles-and-lefschetz/lefschetz-one-one-theorem.md)
- [Hard Lefschetz theorem for compact Kähler manifolds](../kahler-hodge-theory/hard-lefschetz-theorem-for-kahler-manifolds.md)

## Sources

- W. V. D. Hodge, *The topological invariants of algebraic varieties*, in *Proceedings of the International Congress of Mathematicians (Cambridge, MA, 1950)*, Vol. I, AMS, 1952, pp. 182–192.
- P. Deligne, *The Hodge conjecture*, in *The Millennium Prize Problems*, Clay Mathematics Institute / AMS, 2006, pp. 45–53, [Clay Mathematics Institute](https://www.claymath.org/millennium/hodge-conjecture/).
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, II*](https://doi.org/10.1017/CBO9780511615177), Cambridge Studies in Advanced Mathematics 77, Cambridge University Press, 2003, §11.1, Conjecture 11.1 and §11.1.2.
