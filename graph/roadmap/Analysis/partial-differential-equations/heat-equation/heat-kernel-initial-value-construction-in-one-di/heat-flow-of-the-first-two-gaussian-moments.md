# Heat flow from constant, linear and quadratic multiples of a Gaussian

Fix $a,k>0$. For $j=0,1,2$, let $u_j$ be the whole-line heat-kernel solution of $\partial_t u_j=k\partial_x^2u_j$ with initial value $u_j(x,0)=x^j e^{-a x^2}$. Set $d=1+4akt$ and $G=d^{-1/2}\exp(-ax^2/d)$. At each $x\in\mathbb R$ and $t>0$ the three profiles are

$$
u_0(x,t)=G,\qquad u_1(x,t)=\frac{x}{d}G,\qquad u_2(x,t)=\left(\frac{x^2}{d^2}+\frac{2kt}{d}\right)G.
$$

## Depends on

- [Heat-kernel solution](../heat-solution.md): the heat-kernel solution means convolution with the Gaussian kernel at time $kt$. Each datum is a polynomial times a decaying Gaussian, so the integral is absolutely convergent.

## Proof depends on

- [The one-dimensional heat solution as a heat-kernel convolution](../heat-solution-eq-kernel.md): write the convolution with integration variable $y$. Completing the square gives $-ay^2-(x-y)^2/(4kt)=-ax^2/d-d(y-x/d)^2/(4kt)$. The remaining Gaussian is centered at $m=x/d$; its term linear in $y-m$ integrates to zero by oddness.
- [Gaussian integral](../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md): put $c=d/(4kt)$. The centered Gaussian has integral $\sqrt{\pi/c}$, giving the prefactor $G$ after normalization. Integration of $(z e^{-cz^2})^\prime$ over the line shows that its second moment is $1/(2c)$ times its mass, since the boundary values are zero. Thus the multiplier of $G$ for $y^2=(m+(y-m))^2$ is $m^2+1/(2c)$, not just $m^2$. At $t=0$ the formulas recover all three prescribed profiles.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=130), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 3, Problem 1, (1)–(4), printed pp. 120–121. Solving the Cauchy problem for the three Gaussian data at the end of the list on p. 121 is posed as an exercise. The whole-line heat-kernel formula and the convention for diffusivity are given on p. 120.
