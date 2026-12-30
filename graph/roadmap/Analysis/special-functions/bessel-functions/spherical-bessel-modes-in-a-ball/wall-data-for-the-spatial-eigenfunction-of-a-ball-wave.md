# Wall data for the spatial eigenfunction of a ball wave

Let $a,c>0$ and let $B_a$ be the open ball of radius $a$ centered at the origin in $\mathbb R^3$. Let $u(t,x)=T(t)v(x)$ be a solution of $u_{tt}=c^2\Delta u$ on $\mathbb R\times B_a$ that is not identically zero. Assume the factors are real-valued, $T\in C^2(\mathbb R)$ and $v$ is twice continuously differentiable up to the boundary. Write $r=|x|$.

Under either homogeneous wall condition below, $v$ is a nonzero spatial eigenfunction with the corresponding wall data. For the same real separation constant $\lambda$ that gives $T''=-c^2\lambda T$, one has $-\Delta v=\lambda v$ throughout $B_a$.

- **Dirichlet:** If $u(t,x)=0$ on $|x|=a$ for all $t\in\mathbb R$, then $v(x)=0$ on $|x|=a$.
- **Neumann:** If $\partial_r u(t,x)=0$ on $|x|=a$ for all $t\in\mathbb R$, then $\partial_r v(x)=0$ on $|x|=a$. Both radial derivatives are taken from inside the ball along the radius.

## Depends on

- [Separated wave and wall data in a ball](separated-wave-and-wall-data-in-a-ball.md)

## Proof depends on

- [Separation of the ball wave without nodal division](separation-of-the-ball-wave-without-nodal-division.md)
- [Derivative within a set under a fixed scalar action](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-within-a-set-under-a-fixed-scalar-action.md): the multiplier $T(t)$ is constant along a radius at fixed time.

## Sources

- [Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §8.1.4, p. 273, (8.1.17)–(8.1.19)][ivrii2021pde] (not read; unverified).

[ivrii2021pde]: https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=283
