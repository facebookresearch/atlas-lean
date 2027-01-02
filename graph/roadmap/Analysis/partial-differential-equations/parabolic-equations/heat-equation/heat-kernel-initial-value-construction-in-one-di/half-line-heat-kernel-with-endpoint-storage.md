# The half-line heat kernel with storage at the endpoint

Let $\kappa,C>0$. On $x>0$ consider $u_t=\kappa u_{xx}$, with the dynamic endpoint law $C u_t(t,0)=\kappa u_x(t,0+)$. The measure of heat is $m(dx)=dx+C\delta_0(dx)$ on $[0,\infty)$: an initial bulk temperature and an initial endpoint temperature are independent data in $L^2(m)$, whose squared norm is $\int_0^\infty|f(x)|^2dx+C|f(0)|^2$; here $f(0)$ is the endpoint coordinate of the $L^2(m)$ class, not a point value of its bulk restriction. Write $G_t(z)=(4\pi\kappa t)^{-1/2}\exp(-z^2/(4\kappa t))$. For $t>0$, the evolution relative to $m$ has kernel

$$
 K_t(x,y)=G_t(x-y)-G_t(x+y)+L_t(x+y),\qquad L_t(r)=\frac2C\int_0^\infty e^{-v/C}G_t(r+v)\,dv.
$$

This is a strictly positive symmetric kernel of total row mass one, including the endpoint atom. The operators $T_t f(x)=\int K_t(x,y)f(y)\,dm(y)$ form a strongly continuous, positivity-preserving contraction semigroup on real $L^2(m)$, with $T_0=I$. They satisfy the heat equation and endpoint law at positive times. For all $x,y\ge0$ and $s,t>0$ their restart identity is

$$
 K_{t+s}(x,y)=\int_0^\infty K_t(x,z)K_s(z,y)\,dz+C K_t(x,0)K_s(0,y).
$$

If initially one unit of heat is stored at the endpoint and the bulk is empty (so the endpoint temperature is $1/C$, since integration against $C\delta_0$ gives $C$ times the value at zero), the temperature is $K_t(x,0)$ and the fraction still at the endpoint is $e^{\kappa t/C^2}\operatorname{erfc}(\sqrt{\kappa t}/C)$.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Point mass on a measurable set](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md)
- [Integral against a point mass](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/dirac-point-evaluation.md)
- [Strongly continuous semigroups of operators](../../../../operator-theory/bounded-operators/invariant-subspaces-and-orbits/chaotic-semigroups-and-operators/is-czero-semigroup.md)
- [Complementary error function](../fick-diffusion/erfc.md)

## Proof depends on

- [Fundamental solution of the heat equation](../heat-kernel.md)
- [The heat kernel has total mass one](../integral-heat-kernel.md)
- [Tail integral form of the complementary error function](../fick-diffusion/erfc-tail.md)

## Expansion

A good expansion links these prerequisites, which have no page yet:

- The Gaussian heat semigroup on $L^2(\mathbb R)$: convolution with $G_t$ is a contraction, $G_t*G_s=G_{t+s}$, and $t\mapsto G_t*F$ is continuous in $L^2(\mathbb R)$ on $[0,\infty)$, with $G_0*F=F$.
- Smoothness of $(t,x)\mapsto(G_t*F)(x)$ on $(0,\infty)\times\mathbb R$ for $F\in L^2(\mathbb R)$, with $\partial_t=\kappa\partial_x^2$ (the existing heat-convolution pages take bounded data).
- The extension of $L^2(m)$ data to $L^2(\mathbb R)$ whose even part $P$ and odd part $O$ satisfy $CP'=O$ and $P(0)$ equal to the endpoint coordinate: $\sqrt2$ times an isometry, preserved by convolution with $G_t$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=116), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.1, (3.2.3)–(3.2.4), printed pp. 106–107, for the free Gaussian and the Dirichlet image kernel.
- The main result is derived here.
