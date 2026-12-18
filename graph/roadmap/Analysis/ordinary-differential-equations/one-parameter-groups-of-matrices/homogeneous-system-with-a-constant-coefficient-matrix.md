# Homogeneous first-order system with constant matrix coefficients

Fix $K=\mathbb R$ or $K=\mathbb C$ and an $n\times n$ matrix $A=(a_{ij})$ over $K$ independent of time. The homogeneous first-order system with coefficient matrix $A$ is $x'=Ax$: for the unknown differentiable column $x(t)\in K^n$, its equations on the time interval are

$$
x_i'(t)=\sum_{j=1}^n a_{ij}x_j(t).
$$

## Depends on

- [Complex Square Matrix](../../operator-theory/spectral-theory/numerical-range-and-numerical-radius/crouzeix-constant/complex-square-matrix.md)
- [Matrix Operator](../linear-systems-and-fundamental-matrices/matrix-operator.md): matrix–vector multiplication; the linked page gives the real case, and here the action is over $K$.
- [Linear map](../../../Algebra/modules/linear-map.md): the fixed map $x\mapsto Ax$.
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): differentiation of the state with respect to time.

## Related topics

- [Flow of a bounded linear operator](linear-flow.md) and [The flow of a bounded linear operator solves the linear equation](has-deriv-at-linear-flow.md): the exponential flow gives solutions in the real Banach-space setting.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §3.3, pp. 136–137 (componentwise derivative, linear system and solution, constant coefficient matrix and zero forcing); §3.4, p. 140 (the homogeneous constant-coefficient system).
