# Instability of sine modes for the backward heat equation

For each positive integer $m$, take the initial temperature $f_m(x)=e^{-m}\sin(mx)$ on the real line. The functions

$$
u_m(x,t)=e^{m^2t-m}\sin(mx),\qquad t\ge 0,
$$

solve $\partial_t u_m=-\partial_x^2 u_m$ with $u_m(x,0)=f_m(x)$. For each integer $j\ge 0$, the $j$th spatial derivatives of the data converge uniformly to zero:

$$
\lim_{m\to\infty}\sup_{x\in\mathbb R}|f_m^{(j)}(x)|=0.
$$

Yet for every fixed $t>0$, $\sup_{x\in\mathbb R}|u_m(x,t)|\to\infty$ as $m\to\infty$. Thus evolution for positive time is not continuous at zero in the space of smooth functions with bounded derivatives, with uniform convergence in each derivative order.

## Depends on

- [Extended supremum norm on a set](../../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Power series of the exponential function](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Sine basis functions on $(0, 1)$](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-basis-fun.md)

## Proof depends on

- [Second derivative of a Dirichlet sine eigenfunction](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md): the identity on the whole real line, with the argument rescaled from $m\pi x$ to $mx$.
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): its restriction to real arguments gives the time derivative of the exponential factor.

## Expansion

Attach the exponential domination of every fixed power of the frequency in the initial derivative estimates. Hunter, §5.1.3, Example 5.6, p. 132.

## Sources

- John K. Hunter, *Notes on Partial Differential Equations*, UC Davis, revised June 18, 2014, §5.1.3, the display immediately before Example 5.6 and Example 5.6, p. 132. For separated sine modes on a finite interval and time reversal see V. Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=220), §§6.1.1–6.1.2(a), (6.1.5)–(6.1.6), pp. 209–210.

## Related topics

- [Hadamard well-posedness and ill-posedness of operator equations](hadamard-well-posed-operator-equation.md)
