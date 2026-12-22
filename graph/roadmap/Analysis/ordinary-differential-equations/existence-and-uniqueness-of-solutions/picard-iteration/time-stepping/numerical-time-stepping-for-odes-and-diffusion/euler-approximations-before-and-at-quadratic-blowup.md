# A finite Euler iterate at the blowup time of a quadratic ODE

For the real initial value problem $y'=y^2/3$, $y(0)=1$, take explicit Euler steps of size $1$: $Y_0=1$ and $Y_{j+1}=Y_j+Y_j^2/3$ at grid times $x_j=j$. At $x=2$, the iterate $Y_2=52/27$ can be compared with the exact value $y(2)=3$. The next update still gives a finite $Y_3$, but the solution tends to $+\infty$ as $x\uparrow3$ and has no finite value at $3$. Thus a finite Euler iterate need not correspond to an exact endpoint value.

## Depends on

- [Fréchet derivative at a point](../../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the scalar differential equation fixes the derivative from the current state.
- [Is Theta Step](../../../../../numerical-analysis/discretization-of-differential-equations/euler-method/is-theta-step.md): at parameter zero the step uses only the field at the current grid point.

## Proof depends on

- [The Euler tableau gives the explicit Euler step](../../../../../numerical-analysis/discretization-of-differential-equations/runge-kutta-methods/euler-step.md): substitute the quadratic field in the explicit update.
- [Mean value theorem for real functions](../../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): on the forward solution interval $y'\ge0$, so $y\ge1$. Then $(1/y)'=-1/3$, hence $1/y=1-x/3$. The resulting profile solves the IVP on $0\le x<3$ and diverges at the right endpoint.

## Sources

- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6, version 6.12 (December 11, 2026), [§1.7, worked Euler example, printed pp. 57–58](https://www.jirka.org/diffyqs/diffyqs.pdf#page=57), [Table 1.1 and the blowup discussion, p. 59](https://www.jirka.org/diffyqs/diffyqs.pdf#page=59), and [Table 1.2, p. 60](https://www.jirka.org/diffyqs/diffyqs.pdf#page=60). The first unit steps and the exact value at 2 are stated on p. 57; finding the exact solution and verifying that value is posed as Exercise 1.7.1 on p. 58. The blowup at 3 is stated in the discussion on p. 59.
