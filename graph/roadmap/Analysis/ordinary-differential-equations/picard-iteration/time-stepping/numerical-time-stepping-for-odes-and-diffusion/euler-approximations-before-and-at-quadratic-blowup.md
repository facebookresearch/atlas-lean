# Euler approximations before and at quadratic blowup

Consider the initial value problem $y'=y^2/3$, $y(0)=1$. Its solution has $y(2)=3$ but grows without bound as $x$ approaches $3$ from the left. An explicit Euler calculation gives a finite number at either grid point, even though $y(3)$ does not exist.

For example, a step of size $h=1$ gives $52/27$ at $x=2$ and about $3.16232$ at $x=3$. With $h=1/128$, the computed values at the same two points are about $2.97472$ and $87.75769$, respectively. The first of these approximates $3$; the second is an iterate at the blowup time, not an approximation with a finite exact value against which to measure its error.

## Depends on

- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the scalar differential equation fixes the derivative from the current state.
- [Is Theta Step](../../../../numerical-analysis/euler-method/is-theta-step.md): at parameter zero the step uses only the field at the current grid point.

## Computation

With $x_k=kh$ and $Y_0=1$, the Euler update is

$$
Y_{k+1}=Y_k+\frac{h}{3}Y_k^2.
$$

At unit step the first update gives $4/3$. A second update gives $52/27$ and a third gives the quoted value at $x=3$. At step $1/128$ the corresponding indices are $256$ and $384$. The distinction between the two columns is the existence of the exact solution at the sampled time, not the ability to perform the next update.

## Proof depends on

- [The Euler tableau gives the explicit Euler step](../../../../numerical-analysis/runge-kutta-methods/euler-step.md): substitute the quadratic field in the explicit update.
- [Riccati lifespan le of neg](../../../maximal-solutions-and-global-existence/riccati-lifespan-le-of-neg.md): the equality profile with the sign reversed gives the quadratic solution that diverges at the right endpoint.

## Sources

- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6, version 6.12 (December 11, 2026), [§1.7, worked Euler example, printed pp. 57–58](https://www.jirka.org/diffyqs/diffyqs.pdf#page=57), [Table 1.1 and the blowup discussion, p. 59](https://www.jirka.org/diffyqs/diffyqs.pdf#page=59), and [Table 1.2, p. 60](https://www.jirka.org/diffyqs/diffyqs.pdf#page=60).
