# The top Lyapunov exponent for torus area

Let $F$ be a $C^\infty$ diffeomorphism of the flat torus
$\mathbb T^2=(\mathbb R/\mathbb Z)^2$ preserving normalized area $m$.
Write $\lambda_+$ for the first entry of the nonincreasing
[Lyapunov spectrum](../bifurcations-and-chaotic-attractors/lyapunov-spectrum-of-a-smooth-dynamical-system.md)
of $F$ with respect to $m$. More explicitly, on a full-area invariant Borel
set $\Omega$ of Oseledets regular points, put

$$
\lambda_+(z)=\lim_{n\to\infty}\frac{1}{n}\log\sigma_1(D_z F^n).
$$

Here $D_z F^n$ is the derivative of the $n$th iterate at $z$, $\sigma_1$
is its largest singular value for the flat Euclidean metric, and $\log$ is
natural. Use zero off $\Omega$ to represent this almost-everywhere defined
function on the whole torus. The subscript selects the larger exponent,
not a strictly positive one.

## Depends on

- [Toral dynamical system](../../ergodic-theory/lax-approximation-theorem/toral-dynamical-system.md)
- [Lyapunov spectrum of a smooth dynamical system](../bifurcations-and-chaotic-attractors/lyapunov-spectrum-of-a-smooth-dynamical-system.md)

## Proof depends on

None.

## Sources

- ATLAS, *Pesin’s entropy formula for smooth area-preserving torus maps*, revision `ef71538492ad303b6c7319de238b025a49db8e66`, lines 3–7 and 15 (choice of exponent and measure).
- ATLAS, [Lyapunov spectrum of a smooth dynamical system](../bifurcations-and-chaotic-attractors/lyapunov-spectrum-of-a-smooth-dynamical-system.md), Definition, singular-value description. The extension by zero is a convention here.
