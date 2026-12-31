# The variations of the cut solutions are bounded on their half-lines

Use the [smooth normal cuts](normal-cuts-of-the-continued-saddle-branches.md) $x^\pm(t_0,\varepsilon)$ on $L=a+\mathbb RJf(a)$ for the homoclinic solution $\gamma$ with $\gamma(0)=a$ and the smooth $2\pi$-periodic forcing $\varepsilon g(s-t_0,x,\varepsilon)$. Let $X^\pm(s;t_0,\varepsilon)$ be the solutions with $X^\pm(0;t_0,\varepsilon)=x^\pm(t_0,\varepsilon)$, on $s\ge0$ for the sign $+$ and on $s\le0$ for the sign $-$. Then the variations at a fixed time,

$$
\xi^\pm(s;t_0)=\partial_\varepsilon X^\pm(s;t_0,0),
$$

have the following properties.

1. $\xi^\pm$ solves $\xi'=Df(\gamma(s))\,\xi+g(s-t_0,\gamma(s),0)$ on its half-line, and $f(a)\cdot\xi^\pm(0;t_0)=0$.
2. There is a constant $C$ with $\|\xi^+(s;t_0)\|\le C$ for all $s\ge0$ and $\|\xi^-(s;t_0)\|\le C$ for all $s\le0$, for all $t_0\in\mathbb R/(2\pi\mathbb Z)$.

The bound concerns the derivative at $\varepsilon=0$. It is no bound for the remainder of first order on the whole half-line.

## Depends on

- [Smooth normal cuts of the continued saddle branches](normal-cuts-of-the-continued-saddle-branches.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Jacobian matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)

## Proof depends on

- [Open solution domain and first variation](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/first-variation-of-a-nonautonomous-banach-ode.md), for the equation of the variations
- [Smooth normal cuts of the continued saddle branches](normal-cuts-of-the-continued-saddle-branches.md), for the smooth charts of the local stable and unstable curves of the time-$2\pi$ map
- [Local stable and unstable sets at a hyperbolic fixed point](../stable-unstable-manifolds-exist.md), for the definition by orbits, which makes the local stable curve forward invariant
- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md), for the bound between two returns

## Expansion

Give a page to the time-$2\pi$ map in the chart of its local stable curve: it maps the curve into itself, and near the fixed point it is a contraction, uniformly in the phase and in small $\varepsilon$.

## Related results

- [Bounded first-order variation on the stable and unstable tails](bounded-first-variations-on-the-homoclinic-tails.md): the coefficient in a parametrization of the invariant manifolds by orbit time and phase.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, <https://doi.org/10.1090/gsm/140>; in the author's preliminary version, §13.3, pp. 335–337 (not read; unverified): background, for bounded first variations.
- The statement in this form and its proof are derived here.
