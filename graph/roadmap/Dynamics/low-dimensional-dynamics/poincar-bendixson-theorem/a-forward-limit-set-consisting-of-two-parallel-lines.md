# A forward limit set consisting of two parallel lines

In the Euclidean plane consider the autonomous equation

$$
 \dot u=\cos^2 u\,(\sin u-v\cos u),\qquad
 \dot v=\sin u+v\cos u.
$$

Take an initial point $z=(u_0,v_0)\ne(0,0)$ with $-\pi/2<u_0<\pi/2$. Its solution is defined for all real times. Write $\omega_+(z)$ and $\omega_-(z)$ for the sets of finite limits of points on this trajectory along sequences of times tending to $+\infty$ and $-\infty$, respectively. Then

$$
 \omega_-(z)=\{(0,0)\},\qquad
 \omega_+(z)=\{-\pi/2,\pi/2\}\times\mathbb R.
$$

Thus a single complete trajectory can have a disconnected, unbounded forward limit set. The limits here are taken in the plane, not in the open strip containing the trajectory.

## Depends on

- [The Euclidean plane](plane.md)
- [Forward orbit under an autonomous vector field](../../../Analysis/control-theory/nonlinear-controllability-and-stabilisation/forward-orbit.md): the forward orbit starts from one fixed point; negative times describe the same solution followed backward.

## Proof sketch

In the strip set $X=\tan u$ and $Y=v$. Since $\cos u=1/\sqrt{1+X^2}$ there, the displayed field gives $(dX/dt,dY/dt)=(X-Y,X+Y)/\sqrt{1+X^2}$. With $dt/ds=\sqrt{1+X^2}$ and $t(0)=0$, the variable $Z=X+iY$ satisfies $dZ/ds=(1+i)Z$. Thus $e^{-(1+i)s}Z(s)=Z(0)$, and the orbit is

$$
 X=r e^s\cos(s+\theta),\qquad Y=r e^s\sin(s+\theta),
$$

where $r>0$ and $\theta$ describe the initial point $(\tan u_0,v_0)$. Ordinary time and $s$ run to the same two infinities. As $s\to-\infty$, $(\arctan X,Y)$ tends to the origin. In the other direction, $X^2+Y^2\to\infty$. Along any sequence with a finite limit in the original plane, $Y$ must stay bounded, so $|X|\to\infty$ and the limiting first coordinate must be one of $\pm\pi/2$.

Conversely, fix a height $b\in\mathbb R$. In each sufficiently late angular window $|s+\theta-k\pi|\le\pi/4$, the endpoint values of $Y$ straddle $b$. Choose a point of the window with $Y=b$. There $X$ has sign $(-1)^k$ and $|X|\ge r e^s/\sqrt{2}$. Even and odd $k$ therefore realize the two limit points at height $b$.

## Proof depends on

- [Forward uniqueness](../../smooth-dynamics/stability-of-equilibria/eq-on-ici-of-is-integral-curve-on.md): uniqueness for the smooth field and its time reversal identifies the constructed trajectory on both sides of its initial time.
- [The complex exponential is holomorphic and equal to its own derivative](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): the spiral in its new parameter solves $d(X+iY)/ds=(1+i)(X+iY)$.
- [Derivative of an interval integral at the upper endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): in these coordinates $dt/ds=\sqrt{1+X(s)^2}\ge1$. Integrating from zero gives a strictly increasing time function onto $\mathbb R$.
- [Inverse function theorem](../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md): the positive time derivative supplies a differentiable inverse for the change of time.
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): continuity on each angular window gives the prescribed height, applying the theorem to $-Y$ when the endpoint inequalities are reversed.

## Related topics

- [Poincaré–Bendixson theorem](poincare-bendixson.md): this example has an unbounded half-orbit, so it does not contradict the bounded-orbit alternative.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, author’s preliminary version of AMS Graduate Studies in Mathematics 140 (2012), [§6.3, worked example after Lemma 6.7, equation (6.19), printed p. 194](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=205) and [orbit parametrization (6.20) and the two limit sets, p. 195](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=206). The reparametrization and the two inclusions above check the stated limit sets directly from the field.
- Pinned Mathlib: [the tangent and arctangent are inverse on the central strip](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Arctan.lean#L126-L137), [the arctangent limits at both infinities](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Arctan.lean#L192-L196), and [the derivative of the arctangent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/ArctanDeriv.lean#L82-L86). These are coordinate inputs, not a formalization of the example.
