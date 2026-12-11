# Initial-value concavity and parameter comparison for a Riccati period map

For $h\ge0$ consider the period-one scalar equation

$$
 \dot u=u(1-u)-h\bigl(1-\sin(2\pi t)\bigr).
$$

Let $u(t;x,h)$ start at $u(0;x,h)=x$. Where this solution exists through time $1$, define its one-period return by $P_h(x)=u(1;x,h)$. On its domain the return is strictly increasing and strictly concave in $x$. Thus for each $h$ the equation has at most two distinct period-one solutions. At a fixed surviving initial state, the return also satisfies $\partial_h P_h(x)<0$ for $h>0$.

## Depends on

- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the initial-state and parameter derivatives of the scalar return take the other variable as fixed.
- [Oriented interval integral](../../../MeasureTheory/integration/oriented-interval-integral.md): the sensitivities are expressed by integrals on a finite time interval.

## Proof sketch

Write $\theta(t)=\partial_x u(t;x,h)$ along the solution. It satisfies $\dot\theta=(1-2u)\theta$ and $\theta(0)=1$. Consequently $\theta(t)=\exp(\int_0^t(1-2u(s;x,h))\,ds)>0$. At time one this gives

$$
 P_h'(x)=\theta(1),\qquad
 P_h''(x)=-2\theta(1)\int_0^1\theta(s)\,ds<0,
$$

where the primes differentiate the initial state. The domain is an interval if it is nonempty: uniqueness prevents scalar solutions from crossing, and a solution between two that survive through time one cannot escape to infinity before then. A fixed point $P_h(x)=x$ gives a period-one solution by repeating the same segment, since the vector field is period one and solutions are unique. Conversely every period-one solution starts at a fixed point. Three fixed points would give three zeros of $P_h(x)-x$, which is impossible for a strictly concave function.

For the parameter comparison, put $g(t)=1-\sin(2\pi t)$ and $w=\partial_h u$. The forcing in the variation equation is $-g$: $\dot w=(1-2u)w-g$ with $w(0)=0$. Division by the positive homogeneous solution gives $(w/\theta)'=-g/\theta$. Hence

$$
 \partial_h P_h(x)=-\theta(1)\int_0^1\frac{g(s)}{\theta(s)}\,ds<0.
$$

The integral is positive because $g$ is nonnegative throughout the interval and positive on a subinterval.

## Proof depends on

- [The differential of a nonlinear ODE with respect to its initial data](../dependence-on-initial-data/first-variation-of-a-nonautonomous-banach-ode.md): the first variation gives the initial-state derivative on the open solution domain. Applying it to the augmented system with $\dot h=0$ gives the parameter derivative on the same surviving segment.
- [Uniqueness for scalar linear equations through an integrating factor](../linear-systems-and-fundamental-matrices/eq-on-icc-of-has-deriv-within-at-linear.md): the scalar integrating factor gives the exponential formula for $\theta$ and the quotient equation for $w/\theta$.
- [Parameter derivative of a fixed-interval integral](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md): differentiating the time integral in the exponential for $\theta(1)$ introduces $-2\int_0^1\theta(s)\,ds$; the path and its initial-state derivative are continuous near the compact segment.
- [Solutions of locally Lipschitz ODEs that leave every compact set](../maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md): two surviving bounding paths keep every intermediate solution in a compact strip for $0\le t\le1$.
- [Rolle's theorem](../../real-functions/differential-calculus/rolle-theorem.md): three zeros of the return minus the identity would force its second derivative to vanish somewhere between them, contradicting the strict sign.

## Related topics

- [Strict comparison theorem for operator Riccati equations](riccati-comparison-strict.md): comparison of ordered forcing terms is related, but does not give the second derivative of this scalar return.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, author’s preliminary version of AMS Graduate Studies in Mathematics 140 (2012; preface dated April 2012), [§1.6, (1.71)–(1.77), printed pp. 28–29](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=39), [(1.78)–(1.82), p. 30](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=41), and [§2.4, Theorems 2.10–2.11, pp. 46–47](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=57) for differentiating a solution in its initial state and parameters.
- The pinned [negative-second-derivative criterion for strict concavity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Deriv.lean#L280-L286) applies on each interval in the return domain; it is not a statement about this differential equation.
