# Strong local hyperbolicity along a segment into the initial-form cone

Let $q$ be holomorphic on a neighbourhood of a zero $z\in\mathbb C^d$ and not identically zero there, and let $A$ be the lowest nonzero homogeneous term of its Taylor expansion about $z$. Suppose that $q$ passes the [strong test of local hyperbolicity](strong-and-weak-local-hyperbolicity.md) at $z$ in the unit direction $v$, and that $A$ is [hyperbolic](hyperbolicity-in-a-real-direction.md) in direction $v$. Then, for every $u$ in the hyperbolicity cone $K_v(A)$ and every $0\le\alpha\le1$, $q$ passes the strong test at $z$ in the direction of $\alpha v+(1-\alpha)u$.

## Depends on

- [Strong and weak local hyperbolicity](strong-and-weak-local-hyperbolicity.md)
- [Hyperbolicity in a real direction](hyperbolicity-in-a-real-direction.md)

## Proof depends on

- [Geometry of a hyperbolicity cone](open-hyperbolicity-cone.md)
- [Rouché's theorem on a disc](../../../../../Analysis/complex-analysis/cauchy-theory/rouch-s-theorem/rouche-closed-ball.md)

## Proof outline

Let $\epsilon$ be a strong-test radius at $z$ in direction $v$, and take real $y'$ and a unit vector $v'$ with $|y'|,|v'-v|<\epsilon/2$; then $q$ passes the strong test at $z+iy'$ in direction $v'$ with radius $\epsilon/2$. So for real $b$ and $0<t<\epsilon$, the function $s\mapsto q(z+iy'+sb+tv')$ has no zero with $s$ purely imaginary and $|s||b|<\epsilon/2$. As $s\to0$, $q(z+s(\alpha v'+(1-\alpha)u))=s^mA(\alpha v'+(1-\alpha)u)+O(s^{m+1})$, and $A$ does not vanish on the convex hull of $u$ and the $\epsilon/2$-ball about $v$. Hence, for a small $\delta$, the function $s\mapsto q(z+iy'+s(\alpha v'+(1-\alpha)u)+tv')$ has exactly $m$ zeros with $|s|<\delta$ whenever $|y'|$ and $t$ are below $\delta$. Taking $b=\alpha v'+(1-\alpha)u$ above, none of these zeros is purely imaginary, so the signs of their real parts do not change as $\alpha$, $y'$ and $t$ vary. At $\alpha=1$ they are the zeros of $s\mapsto q(z+iy'+(s+t)v')$, whose real parts are $t$ less than those of the zeros of $s\mapsto q(z+iy'+sv')$, which the strong test makes nonpositive. Therefore $q(z+iy'+s(\alpha v'+(1-\alpha)u))\ne0$ for $0<s<\delta$ and every $\alpha\in[0,1]$.

## Sources

- Yuliy Baryshnikov and Robin Pemantle, “Asymptotics of multivariate sequences, part III: quadratic points”, *Advances in Mathematics* 228 (2011), 3127–3206, [§2.4, Theorem 2.14 and its proof](https://doi.org/10.1016/j.aim.2011.08.004) (read in arXiv:0810.4898v3, pp. 15–16; numbering of v3).
- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition (Cambridge University Press, 2024), §11.2.4, proof sketch of Lemma 11.27, printed p. 371. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
