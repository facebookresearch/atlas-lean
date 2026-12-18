# Heat flow from constant, linear and quadratic multiples of a Gaussian

Fix $a,k>0$. For $j=0,1,2$, let $u_j$ be the whole-line heat-kernel solution of $\partial_t u_j=k\partial_x^2u_j$ with initial value $u_j(x,0)=x^j e^{-a x^2}$, that is, $u_j(x,t)=(4\pi kt)^{-1/2}\int_{\mathbb R}e^{-(x-y)^2/(4kt)}\,y^je^{-ay^2}\,dy$ for $t>0$ (the heat-kernel solution of $x^je^{-ax^2}$ at time $kt$). Set $d=1+4akt$ and $G=d^{-1/2}\exp(-ax^2/d)$. At each $x\in\mathbb R$ and $t>0$ the three profiles are

$$
u_0(x,t)=G,\qquad u_1(x,t)=\frac{x}{d}G,\qquad u_2(x,t)=\left(\frac{x^2}{d^2}+\frac{2kt}{d}\right)G.
$$

## Depends on

- [Heat-kernel solution](../heat-solution.md)

## Proof depends on

- [The one-dimensional heat solution as a heat-kernel convolution](../heat-solution-eq-kernel.md)
- [Gaussian integral](../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=130), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 3, Problem 1, (1)–(4), printed pp. 120–121: the whole-line heat-kernel formula and the convention for diffusivity, p. 120; the three Gaussian data appear at the end of the list of initial data in Problem 1, p. 121, which asks for the solutions without printing them. The main result is derived here.
