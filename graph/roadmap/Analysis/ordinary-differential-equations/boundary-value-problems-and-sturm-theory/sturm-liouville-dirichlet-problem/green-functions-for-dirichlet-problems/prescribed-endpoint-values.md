# Green representation with prescribed endpoint values

Let $Lu=au''+bu'+cu$ on $[0,1]$ have real continuous coefficients with $a(x)>0$ for every $x\in[0,1]$. Suppose the homogeneous Dirichlet problem for $L$ has only the zero solution, and denote its Green function by $g$. Given a continuous real forcing $f$ and endpoint values $\alpha_0,\alpha_1\in\mathbb R$, the solution of $Lu=f$ with $u(0)=\alpha_0$ and $u(1)=\alpha_1$ is given, for $0<x<1$, by

$$
u(x)=\int_0^1 g(x,y)f(y)\,dy
       +\alpha_1 a(1)\,\partial_y g(x,1)
       -\alpha_0 a(0)\,\partial_y g(x,0).
$$

The boundary derivatives are taken in the second argument, from inside the interval.

## Depends on

- [Dirichlet realization of a second-order ordinary differential expression](second-order-dirichlet-realization.md)
- [Classical Green function for a second-order Dirichlet problem](classical-dirichlet-green-function.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Partial derivative as the derivative of a coordinate slice](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv-spec.md)

## Proof depends on

- [Dirichlet solution from a classical Green function](green-integral-solution.md)
- [Two-solution formula for the Dirichlet Green function](two-solution-dirichlet-green-formula.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, chapter 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf), World Scientific, 2001, §10.3, (10.20)–(10.23), p. 256; (10.26), p. 258, and its representation and direct verification, p. 259.
