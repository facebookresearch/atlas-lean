# Kernel vectors are velocities of curves in a regular level set

Let $E$ be a real
normed space, not necessarily complete, $f : E \to \mathbb{R}$ a function that is $C^1$ at a point
$x \in E$, $c \in \mathbb{R}$ with $f(x) = c$, and suppose the derivative
$Df(x) : E \to \mathbb{R}$ is surjective. Then for every $v \in E$ with $Df(x)v = 0$ there is a
curve $\gamma : \mathbb{R} \to E$ with $\gamma(0) = x$, $\gamma'(0) = v$ and $f(\gamma(t)) = c$
for all $t \in \mathbb{R}$. The usual statement, for a $C^1$ function on a Banach space, is a
special case.

Proof: Use the implicit function theorem on the finite-dimensional plane spanned by $v$ and a
preimage of $1$ to construct a local curve tangent to the kernel vector, then compose it with a
bounded arctangent reparametrization to obtain a curve on all of $\mathbb{R}$
(implicit function theorem, Banach space version:
https://en.wikipedia.org/wiki/Implicit_function_theorem).

## Sources

- J. M. Lee, Introduction to Smooth Manifolds, 2nd ed., Theorem 5.12.
