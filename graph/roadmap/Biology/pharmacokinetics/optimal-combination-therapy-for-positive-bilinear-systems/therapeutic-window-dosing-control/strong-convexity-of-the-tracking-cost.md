# Strong convexity of the one-compartment tracking cost

Fix real $T,k,V,q,r,D>0$ and $q_T,C_0\ge 0$, where $D$ is the constant target.
Let $H=L^2([0,T];\mathbb R)$ for Lebesgue measure, with controls identified almost
everywhere and no sign restriction. For $u\in H$ let $C_u$ be the absolutely continuous
state with $C_u(0)=C_0$ and $C_u'=-kC_u+u/V$ almost everywhere. Define

$$
J(u)=\frac{q_T}{2}(C_u(T)-D)^2+
\frac12\int_0^T\big(q(C_u(t)-D)^2+r u(t)^2\big)\,dt.
$$

The cost is continuous and coercive on $H$, with $J(u)\ge r\|u\|_2^2/2$. For all
$u,v\in H$ and $0\le\theta\le 1$,

$$
J((1-\theta)u+\theta v)\le(1-\theta)J(u)+\theta J(v)
-\frac{r}{2}\theta(1-\theta)\|u-v\|_2^2.
$$

In particular $J$ is strictly convex and attains its minimum at exactly one element of $H$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Is Solution](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-solution-2.md)
- [Coercive functional](../../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/coercive-functional.md)
- [Convex and strictly convex functions](../../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/convex-and-strictly-convex-functions.md)

## Proof depends on

- [State and terminal maps for square-integrable inputs](one-compartment-state-and-terminal-maps.md)
- [Minimisation of a coercive convex functional](../../../../Analysis/hilbert-spaces/weak-lower-semicontinuity-and-minimization/minimum-of-a-coercive-convex-functional.md)

## Expansion

Check that the uniform state estimate gives continuity of the integral and endpoint costs,
and that the convexity bound still gives uniqueness for $q_T=0$.

## Sources

The estimate for the shifted terminal cost on $L^2$ is derived here.
E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Springer (1998), §8.3, (8.37)–(8.41), pp. 372–374, for background on tracking.
