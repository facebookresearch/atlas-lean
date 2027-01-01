# Velocities of curves in a level set lie in the kernel of the derivative

Let $E$ be a
real normed space, $c \in \mathbb{R}$, $f : E \to \mathbb{R}$ and $x \in E$. If a curve
$\gamma : \mathbb{R} \to E$ satisfies $\gamma(0) = x$, has derivative $v$ at $0$, and satisfies
$f(\gamma(t)) = c$ for all $t$ in a neighbourhood of $0$, then $Df(x)v = 0$. No differentiability
of $f$ is assumed: if $f$ is not differentiable at $x$, then $Df(x) = 0$ by convention. The usual
statement, for $f$ differentiable at $x$ and a curve lying in the level set for all
$t \in \mathbb{R}$, is a special case.

Proof: If $f$ is not differentiable at $x$, the derivative is zero. Otherwise apply the chain rule
to $f \circ \gamma$, then compare its derivative with that of the constant function, which agrees
with it near $0$ by the level-set equation.

## Sources

- J. M. Lee, Introduction to Smooth Manifolds, 2nd ed., Theorem 5.12; https://en.wikipedia.org/wiki/Tangent_space.
