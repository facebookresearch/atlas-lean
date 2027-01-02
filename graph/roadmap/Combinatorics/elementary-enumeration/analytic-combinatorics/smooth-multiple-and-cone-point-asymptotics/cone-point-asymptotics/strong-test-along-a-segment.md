# Strong local hyperbolicity along a segment into the initial-form cone

Let $q$ be holomorphic on a neighbourhood of a zero $z\in\mathbb C^d$ and not identically zero there, and let $A$ be the lowest nonzero homogeneous term of its Taylor expansion about $z$. Suppose that $q$ passes the [strong test of local hyperbolicity](strong-and-weak-local-hyperbolicity.md) at $z$ in the unit direction $v$, and that $A$ is [hyperbolic](directional-hyperbolicity/hyperbolicity-in-a-real-direction.md) in direction $v$. Then, for every $u$ in the hyperbolicity cone $K_v(A)$ and every $0\le\alpha\le1$, $q$ passes the strong test at $z$ in the direction of $\alpha v+(1-\alpha)u$.

## Depends on

- [Strong and weak local hyperbolicity](strong-and-weak-local-hyperbolicity.md)
- [Hyperbolicity in a real direction](directional-hyperbolicity/hyperbolicity-in-a-real-direction.md)

## Proof depends on

- [Geometry of a hyperbolicity cone](directional-hyperbolicity/open-hyperbolicity-cone.md)
- [Rouché's theorem on a disc](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md)
- [Hurwitz’s nonvanishing alternative in several variables](../../../../../Analysis/complex-analysis/several-complex-variables/locally-uniform-limits-of-holomorphic-functions/hurwitz-limit-in-several-variables.md): the case of one variable.

## Proof outline

Let $m\ge1$ be the degree of $A$. A smaller strong-test radius still passes, so take a strong-test radius $\epsilon$ at $z$ in direction $v$ for which the closed $2\epsilon$-ball about $z$ lies in the domain of $q$. For $\alpha=1$ the claim is the hypothesis. Fix a closed ball $\bar B$ about $u$ inside the open cone $K_v(A)$, and let $C$ be the set of all $w=\alpha v+(1-\alpha)u'$ with $0\le\alpha\le1$ and $u'\in\bar B$. It is compact and lies in the convex cone $K_v(A)$, where $A(x)/A(v)>0$, so $|A|$ is bounded away from zero on $C$. Put $R=\max_{w\in C}|w|\ge|v|=1$.

First fix a contour. As $s\to0$, $q(z+sw)=s^mA(w)+O(|s|^{m+1})$ uniformly for $w\in C$. Hence there is a $\rho>0$ with $R\rho\le\epsilon/2$ such that, for every $w\in C$, the only zero of $s\mapsto q(z+sw)$ with $|s|\le\rho$ is $s=0$, of order $m$. Let $\kappa>0$ be the minimum of $|q(z+sw)|$ over $|s|=\rho$ and $w\in C$.

Then, with $\rho$ fixed, bound the perturbations. For $w\in C$, real $y'$ and $t\ge0$, write $F_t(s)=q(z+iy'+sw+tv)$. By uniform continuity there is an $\eta$ with $0<\eta\le\epsilon/2$ such that $|F_t(s)-q(z+sw)|<\kappa/2$ whenever $|s|=\rho$, $w\in C$, $|y'|\le\eta$ and $0\le t\le\eta$. For all these parameters $|F_t|>\kappa/2$ on the circle $|s|=\rho$, and by Rouché's theorem $F_t$ has exactly $m$ zeros with $|s|<\rho$, counted with multiplicity.

Let $0<t\le\eta$. No zero of $F_t$ with $|s|<\rho$ lies on the imaginary axis: for $s=i\sigma$ with $\sigma$ real, the point is $z+tv+i(y'+\sigma w)$ with $|y'+\sigma w|\le\eta+R\rho\le\epsilon$, which the strong test in direction $v$ excludes. With $u'$, $y'$ and $t$ fixed, the $m$ zeros vary continuously with $\alpha\in[0,1]$, so the number of them with positive real part does not depend on $\alpha$. At $\alpha=1$, where $w=v$, this number is zero: for $s=a+ib$ with $a>0$ and $|s|<\rho$, the point is $z+(t+a)v+i(y'+bv)$ with $0<t+a<\epsilon$ and $|y'+bv|\le\epsilon$, which the strong test excludes too. So, for every $w\in C$, $F_t$ has no zero in the half-disc given by $|s|<\rho$ and $\operatorname{Re}s>0$.

Now let $t\to0$. Then $F_t\to F_0$ uniformly on this half-disc, so by Hurwitz's theorem $F_0$ either has no zero there or vanishes identically there. In the second case $F_0(\rho)=0$ by continuity, which contradicts $|F_0(\rho)|>\kappa/2$. Therefore $q(z+iy'+sw)\ne0$ for $0<s<\rho$, every real $y'$ with $|y'|\le\eta$ and every $w\in C$.

Finally, let $\alpha<1$ and put $w_0=\alpha v+(1-\alpha)u$, which is nonzero because $A(w_0)\ne0=A(0)$. As $u'$ ranges over $\bar B$, the vectors $w=\alpha v+(1-\alpha)u'$ fill a closed ball of positive radius about $w_0$, so the vectors $w/|w_0|$ fill one about the unit vector $w_0/|w_0|$. For these $w$, taking $s=\tau/|w_0|$ above gives $q(z+\tau w/|w_0|+iy')\ne0$ for $0<\tau<\rho|w_0|$ and $|y'|\le\eta$, which is the strong test at $z$ in the direction of $w_0$, with a sufficiently small radius.

## Related results

- [Strong hyperbolicity along a segment into the initial cone](strong-hyperbolicity-along-a-segment.md): the same conclusion for $q=Q\circ\exp$ with $Q$ a nonzero Laurent polynomial.

## Sources

- Yuliy Baryshnikov and Robin Pemantle, “Asymptotics of multivariate sequences, part III: quadratic points”, *Advances in Mathematics* 228 (2011), 3127–3206, [§2.4, Theorem 2.14 and its proof](https://doi.org/10.1016/j.aim.2011.08.004) (read in arXiv:0810.4898v3, pp. 15–16; numbering of v3).
- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition (Cambridge University Press, 2024), §11.2.4, proof sketch of Lemma 11.27, printed p. 371. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
