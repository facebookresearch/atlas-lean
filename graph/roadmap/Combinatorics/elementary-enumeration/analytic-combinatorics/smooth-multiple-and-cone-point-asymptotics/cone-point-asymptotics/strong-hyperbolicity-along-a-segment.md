# Strong hyperbolicity along a segment into the initial cone

A direction in the hyperbolicity cone of the initial form that contains a direction of strong hyperbolicity may be joined to it by a segment along which the strong test keeps passing.

**Lemma.** Let $q = Q \circ \exp$ for a nonzero Laurent polynomial $Q$, let $q(z) = 0$ at $z = x + iy$, and let $A$ be the initial homogeneous form of $q$ there. Suppose $q$ is [strongly hyperbolic](strong-and-weak-local-hyperbolicity.md) at $z$ in the unit direction $v$, and let $u$ belong to the [hyperbolicity cone](directional-hyperbolicity/hyperbolicity-in-a-real-direction.md) $K_v(A)$ of $A$ that contains $v$. Then $q$ is strongly hyperbolic at $z$ in the unit direction along $\alpha v + (1 - \alpha) u$ for every $\alpha \in [0, 1]$; in particular, taking $\alpha = 0$, in the unit direction along $u$.

The proof fixes a radius $\epsilon$ that passes the strong test at $z$ in direction $v$, and works at the points $x + iy'$ and directions $v'$ within $\epsilon/2$ of $y$ and $v$, where $\epsilon/2$ passes; since the strong test in a direction makes $A$ hyperbolic in it, the ball of radius $\epsilon/2$ about $v$ lies in $K_v(A)$. Expanding $q$ about $z$ in the complex parameter $s$ along $\alpha v' + (1 - \alpha)u'$, for $u'$ in a small closed ball about $u$ inside $K_v(A)$, gives $s^m A(\alpha v' + (1-\alpha)u')$ to leading order, and $A$ does not vanish on the convex hull of that ball and the ball about $v$, so the leading coefficient is bounded away from zero there. Take $\delta$ small enough, and then $y'$ close enough to $y$ and $t > 0$ small enough in terms of $\delta$. The function $s \mapsto q(x + iy' + s(\alpha v' + (1-\alpha)u') + tv')$ then has exactly $m$ roots of modulus below $\delta$, by Rouché's theorem; none of them is purely imaginary, by the strong test at $x + iy'$ in direction $v'$ applied to purely imaginary increments, so their real parts keep one sign as $\alpha$, $v'$, $u'$, $y'$ and $t$ vary in these ranges. At $\alpha = 1$ those real parts are negative, which gives the conclusion for every $\alpha$, and for the directions near each of them that the strong test requires.

## Depends on

- [Strong and weak local hyperbolicity](strong-and-weak-local-hyperbolicity.md)
- [Hyperbolicity in a real direction](directional-hyperbolicity/hyperbolicity-in-a-real-direction.md)

## Proof depends on

- [Geometry of a hyperbolicity cone](directional-hyperbolicity/open-hyperbolicity-cone.md)
- [Local hyperbolicity and the initial form](initial-form-between-local-hyperbolicities.md)
- [Rouché's theorem on a disc](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md)

## Sources

- Y. Baryshnikov and R. Pemantle, ["Asymptotics of multivariate sequences, part III: quadratic points"](https://doi.org/10.1016/j.aim.2011.08.004), *Advances in Mathematics* 228 (2011), 3127–3206; numbering of arXiv:0810.4898v3: §2.4, Theorem 2.14 with its proof, which the paper credits to a technique of Gårding used in the proof of Atiyah, Bott and Gårding's Lemma 3.22. The theorem is stated there for an analytic function; this page states it for $q = Q \circ \exp$, the case its proof's inputs are available for here and the only one the pages below it use. The paper's proof varies the direction $v'$ and the point $y'$ alone; letting $u'$ range over a small ball about $u$, as above, is what the definition of the strong test asks for at $\alpha = 0$.
- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition (Cambridge University Press, 2024), §11.2.4, the proof sketch of Lemma 11.27, printed pp. 371–372, which quotes this result as the first step of both semicontinuity statements. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
