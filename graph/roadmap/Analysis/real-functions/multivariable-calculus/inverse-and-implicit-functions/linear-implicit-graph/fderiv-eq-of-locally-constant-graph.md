# Derivative of a given implicit solution

Let $E,F,G$ be real normed spaces. Suppose
$g:E\to F$ is differentiable at $x$ with derivative $T$, and $H:E\times F\to G$ is
differentiable at $(x,g(x))$ with derivative $A$. Assume $H(t,g(t))$ is constant near $x$.
If the second block $B:v\mapsto A(0,v)$ is a continuous linear isomorphism, then
$T=-B^{-1}\circ A_x$, where $A_x(u)=A(u,0)$.

## Sources

- Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.5, Theorem 8.5.6 and Proposition 8.5.5, p. 55. The source constructs the local solution of a $C^1$ zero-level equation in Euclidean spaces. The derivative identity for an already differentiable solution on any locally constant level in real normed spaces is derived here.
