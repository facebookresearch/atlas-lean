# Separation of the ball wave without nodal division

Let $a,c>0$ and let $B_a$ be the open ball of radius $a$ centered at the origin in $\mathbb R^3$. Let $T$ and $v$ be real-valued, with $T\in C^2(\mathbb R)$ and $v$ twice continuously differentiable up to the boundary of $B_a$. Suppose $u(t,x)=T(t)v(x)$ is not identically zero and satisfies $u_{tt}=c^2\Delta u$ on $\mathbb R\times B_a$. Here $\Delta$ is the sum of the three second spatial coordinate derivatives.

There exists $\lambda\in\mathbb R$ such that

$$
-\Delta v(x)=\lambda v(x)\quad(x\in B_a),\qquad
T''(t)=-c^2\lambda T(t)\quad(t\in\mathbb R).
$$

The same $\lambda$ applies throughout the ball and at every time, including where either factor vanishes.

## Depends on

- [Separated wave and wall data in a ball](separated-wave-and-wall-data-in-a-ball.md)

## Proof depends on

- [Second-order Leibniz rule](../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-pderiv-mul.md): in the time variable the spatial factor is constant.
- [Derivative within a set under a fixed scalar action](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-within-a-set-under-a-fixed-scalar-action.md): in each spatial coordinate the time factor is constant for both differentiations.

## Sources

- [Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §8.1.4, p. 273, (8.1.17)–(8.1.19)][ivrii2021pde] (not read; unverified).

[ivrii2021pde]: https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=283
