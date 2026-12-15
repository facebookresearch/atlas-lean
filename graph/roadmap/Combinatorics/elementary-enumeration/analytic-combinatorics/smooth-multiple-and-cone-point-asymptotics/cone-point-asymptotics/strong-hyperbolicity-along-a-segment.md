# Strong hyperbolicity along a segment into the initial cone

A direction in which the initial form is hyperbolic may be joined to a direction of strong hyperbolicity by a segment along which the strong test keeps passing.

**Lemma.** Let $f$ be holomorphic near $z = x + iy$ with $f(z) = 0$, let $A$ be its initial homogeneous form there, and suppose $f$ is [strongly hyperbolic](strong-and-weak-local-hyperbolicity.md) at $z$ in the unit direction $v$. Let $u$ belong to the [hyperbolicity cone](hyperbolicity-in-a-real-direction.md) $K_v(A)$ of $A$ that contains $v$. Then $f$ is strongly hyperbolic at $z$ in the direction $\alpha v + (1 - \alpha) u$ for every $\alpha \in [0, 1]$; in particular, taking $\alpha = 0$, in the direction $u$.

The proof fixes a radius $\epsilon$ that passes the strong test at $z$ in direction $v$, and works at the points $x + iy'$ and directions $v'$ within $\epsilon/2$ of $y$ and $v$, where $\epsilon/2$ passes. Expanding $f$ about $z$ in the complex parameter $s$ along $\alpha v' + (1 - \alpha)u$ gives $s^m A(\alpha v' + (1-\alpha)u)$ to leading order, and $A$ does not vanish on the convex hull of $u$ and the ball of radius $\epsilon/2$ about $v$, so that leading coefficient is bounded away from zero there. For a small enough $\delta$ the function $s \mapsto f(x + iy' + s(\alpha v' + (1-\alpha)u) + tv')$ then has exactly $m$ roots of modulus below $\delta$; none of them is purely imaginary, by the strong test at $x + iy'$ in direction $v'$ applied to purely imaginary increments, so their real parts keep one sign as $\alpha$, $v'$ and $y'$ vary. At $\alpha = 1$ those real parts are negative, which gives the conclusion for every $\alpha$.

## Depends on

- [Strong and weak local hyperbolicity](strong-and-weak-local-hyperbolicity.md)
- [Hyperbolicity in a real direction](hyperbolicity-in-a-real-direction.md)

## Proof depends on

- [Geometry of a hyperbolicity cone](open-hyperbolicity-cone.md)

## Sources

- Y. Baryshnikov and R. Pemantle, ["Asymptotics of multivariate sequences, part III: quadratic points"](https://doi.org/10.1016/j.aim.2011.08.004), *Advances in Mathematics* 228 (2011), 3127–3206; numbering of arXiv:0810.4898v3: §2.4, Theorem 2.14 with its proof, which the paper credits to a technique of Gårding used in the proof of Atiyah, Bott and Gårding's Lemma 3.22.
- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition (Cambridge University Press, 2024), §11.2.4, the proof sketch of Lemma 11.27, printed pp. 371–372, which quotes this result as the first step of both semicontinuity statements. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
