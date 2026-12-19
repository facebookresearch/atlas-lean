# Monomorphic invasion fronts in phenotype-structured pressure-driven models

**Model.** Cells at position $x\in\mathbb R$ carry a phenotype $y\in(0,Y)$, $Y > 0$, where small $y$ means high proliferation and low motility and large $y$ the reverse. With $n_\varepsilon(t,x,y)\ge 0$ the density, $\rho_\varepsilon=\int_0^Y n_\varepsilon\,dy$ the cell density and $P_\varepsilon=\Pi[\rho_\varepsilon]$ the pressure, the rescaled pressure-driven model is

$$\varepsilon\,\partial_t n_\varepsilon-\varepsilon\,\partial_x\!\big(n_\varepsilon\,\mu(y)\,\partial_x P_\varepsilon\big)=\varepsilon^2\,\partial_{yy}^2 n_\varepsilon+n_\varepsilon\,R(y,P_\varepsilon),$$

with zero-flux conditions at $y=0$ and $y=Y$ and [fitness](fitness.md) $R(y,P)=r(y)-P/P_M$, $P_M>0$. Assume:

- the pressure law $\Pi$ is continuous on $[0,\infty)$ with $\Pi(0)=0$, differentiable with $\Pi'(\rho)>0$ for $\rho>0$, and $\Pi(\rho_M)=P_M$ for some $\rho_M>0$; $\Pi^{-1}:[0,P_M]\to[0,\rho_M]$ is a continuous, strictly increasing inverse of $\Pi$ on these intervals;
- the mobility $\mu$ is nondecreasing on $[0,Y]$ with $0<\mu(0)<\mu(Y)$;
- the proliferation rate $r$ is continuous and strictly decreasing on $[0,Y]$, differentiable on $(0,Y)$, with $r(0)=1$ and $r(Y)=0$.

**Formal fronts.** In the travelling coordinate $z=x-ct$, substituting $n_\varepsilon=e^{u/\varepsilon}$ and dividing by $n_\varepsilon$ leaves the [WKB residual](wkb-residual.md)

$$-\big(c+\mu(y)P'(z)\big)\,\partial_z u-\varepsilon\,\mu(y)P''(z)-\varepsilon\,\partial^2_{yy}u-(\partial_y u)^2-R\big(y,P(z)\big).$$

A [formal monomorphic front](formal-front.md) with speed $c>0$ consists of functions $P(z)\in[0,P_M]$, $\rho(z)\in[0,\rho_M]$, $\bar y(z)\in[0,Y]$ and $u(z,y)$ such that:

- they have a [formal approximation](formal-approximation.md): there are $N_\varepsilon(z,y)\ge0$, $\varepsilon>0$, integrable in $y$ on $(0,Y)$ with $\partial_yN_\varepsilon=0$ at $y=0$ and $y=Y$, positive with $\varepsilon\log N_\varepsilon(z,y)\to u(z,y)$ where $P(z)>0$ and $0<y<Y$, and with $\int_0^Y N_\varepsilon(z,y)f(y)\,dy\to\rho(z)f(\bar y(z))$ for every $z$ and every $f$ continuous on $[0,Y]$, as $\varepsilon\to0^+$; that is, $N_\varepsilon(z,\cdot)\approx\rho(z)\,\delta_{\bar y(z)}$;
- $P(z)=P_M\,r(\bar y(z))$ and $\rho(z)=\Pi^{-1}(P(z))$;
- $\bar y$ is nondecreasing and $\rho$ nonincreasing, both strictly monotone on the occupied region $\{P>0\}$; $\bar y\to0$ and $\rho\to\rho_M$ as $z\to-\infty$, and $\bar y\to Y$ and $\rho\to0$ as $z\to+\infty$;
- wherever $P(z)>0$: $\bar y(z)\in(0,Y)$; $u(z,\cdot)\le0$ on $[0,Y]$ with $u(z,\bar y(z))=0$, $\partial_yu(z,\bar y(z))=0$ and $\partial^2_{yy}u(z,\bar y(z))<0$; the residual with $\varepsilon=0$ (the constrained Hamilton–Jacobi equation) vanishes for $0<y<Y$; and

    $$\Big(c+\mu(\bar y)\frac{dP}{dz}\Big)\frac{d\bar y}{dz}=\frac{\partial_y R(\bar y,P)}{\partial_{yy}^2 u(z,\bar y)},$$

  with classical derivatives wherever a derivative occurs.

The densities $N_\varepsilon$ are not required to solve the model: only the leading-order equation, the residual at $\varepsilon = 0$, is imposed, and no convergence of solutions of the model is asserted.

**Theorem.** There is a minimal speed $c^\ast>0$: the least $s\ge0$ such that every speed $c>s$ admits a formal monomorphic front. For $c>c^\ast$ the phenotype $\bar y(z)$ therefore increases from $0$ towards $Y$ across the front while $\rho(z)$ decreases from $\rho_M$: proliferative cells occupy the bulk and highly mobile, weakly proliferative cells lead the invasion.

## Sources

- T. Lorenzi, K. J. Painter, C. Villa, "Phenotype structuring in collective cell migration: a tutorial of mathematical models and methods", J. Math. Biol. (2025), Section "Concentration phenomena across travelling waves", Equations (17), (49), (57), (58), (61)–(63), (65), (66), (68), <https://doi.org/10.1007/s00285-025-02223-y>, PMCID PMC12084280.
