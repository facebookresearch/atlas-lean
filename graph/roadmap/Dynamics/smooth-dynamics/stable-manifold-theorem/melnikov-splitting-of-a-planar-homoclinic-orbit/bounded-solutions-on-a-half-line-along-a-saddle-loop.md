# Bounded solutions on a half-line of the linear equation along a saddle loop

Let $U\subseteq\mathbb R^2$ be open, $f:U\to\mathbb R^2$ smooth, $f(p)=0$, and let $Df(p)$ have eigenvalues $\lambda_s<0<\lambda_u$. Let $\gamma:\mathbb R\to U$ be a nonconstant solution of $\gamma'=f(\gamma)$ with $\gamma(s)\to p$ at both ends. Put $a=\gamma(0)$ and $A(s)=Df(\gamma(s))$, and let $I$ be one of the half-lines $[0,\infty)$ and $(-\infty,0]$.

1. The solutions of $\xi'=A(s)\xi$ that are bounded on $I$ are the multiples $c\,f(\gamma(s))$, $c\in\mathbb R$.
2. Let $b:I\to\mathbb R^2$ be continuous. The problem

    $$
    \xi'=A(s)\xi+b(s)\ \text{on } I,\qquad f(a)\cdot\xi(0)=0,
    $$

    has at most one solution that is bounded on $I$.

## Depends on

- [Hyperbolic saddle](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-saddle.md)
- [Jacobian matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)

## Proof depends on

- [The bounded adjoint line along a planar saddle loop](weighted-normal-along-a-saddle-loop.md), for the decay of the weighted normal and the transport law of the determinant with $\gamma'$
- [Uniqueness for homogeneous linear equations](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md)

## Expansion

Compare item 1 with the statements on decaying solutions of the variational equation in the literature on homoclinic orbits.

## Related results

- [One-sided decay and the tangent and normal spaces along a homoclinic orbit](one-sided-decay-and-tangent-spaces.md): the solutions that tend to zero at one end.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, <https://doi.org/10.1090/gsm/140>; in the author's preliminary version, §13.3, pp. 335–337 (not read; unverified): background, for the linear equation along the loop.
- The statement in this form and its proof are derived here.
