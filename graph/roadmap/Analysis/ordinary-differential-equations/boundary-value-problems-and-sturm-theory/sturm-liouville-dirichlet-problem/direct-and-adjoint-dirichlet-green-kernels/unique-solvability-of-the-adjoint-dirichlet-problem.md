# Unique solvability of the adjoint Dirichlet problem

Let $I=[0,1]$, let $a\in C^2(I;\mathbb R)$ be strictly positive, $b\in C^1(I;\mathbb C)$, and $c\in C(I;\mathbb C)$. Consider the differential expressions

$$
Au=au''+bu'+cu,\qquad A^*v=(av)''-(\overline b v)'+\overline c v.
$$

Impose zero values at both endpoints on each unknown. Suppose $Au=0$ has no nonzero $C^2(I;\mathbb C)$ solution with those boundary values. Then for each $h\in C(I;\mathbb C)$ there is exactly one $v\in C^2(I;\mathbb C)$ satisfying

$$
A^*v=h,\qquad v(0)=v(1)=0.
$$

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Fundamental matrix of a linear system](../../../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): choose nonzero homogeneous solutions vanishing at opposite endpoints. They are independent because a common nonzero multiple would be a homogeneous Dirichlet solution; initial-value uniqueness prevents their Wronskian from vanishing at any point.
- [Wronskian](../../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md): the two-solution Green formula (10.21)–(10.23) divides by $a(y)W(y)$. Its kernel gives a direct solution for each continuous forcing by Proposition 10.12; uniqueness follows from the trivial homogeneous kernel.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): for any homogeneous adjoint solution $v$ and a direct solution with $Au=f$, integration by parts gives $\int_I\overline v f=\int_I\overline{A^*v}u=0$. The boundary terms vanish because both endpoint values are zero for both functions.
- [Vectors with the same inner product against every vector are equal](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/inner-product-nondegenerate.md): take $f=v$, which is continuous. Then $\int_I |v|^2=0$, so $v=0$ everywhere by continuity. With the adjoint homogeneous kernel now trivial, repeat the two-solution Green construction for $A^*$, whose leading coefficient is also $a$.

## Expansion

Attach the Dirichlet two-solution Green construction (10.19)–(10.23) and Proposition 10.12, used on pp. 257–258 first for the direct problem and then for its adjoint.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=15), §10.3, the argument beginning after Example 10.13 on p. 257 and ending immediately before (10.25) on p. 258; §10.2, Proposition 10.8, (10.4)–(10.6), pp. 249–251, and the adjoint endpoint condition on p. 251; §10.3, Proposition 10.12 and (10.19)–(10.23), pp. 255–256.
