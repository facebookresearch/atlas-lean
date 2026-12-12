# Dasgupta-Heal optimal depletion with an essential resource

In a utilitarian capital-resource economy with Cobb-Douglas production and an essential resource, discounted optimal paths satisfy the Hotelling efficiency condition, and with positive discounting consumption eventually declines to zero.

**Setting.** Output is $F(K,R)=K^{a}R^{b}$ with $a>b>0$ and $a+b\le1$. Capital evolves by $\dot K=F(K,R)-C$ with $K_0>0$, and the stock by $\dot S=-R$ with $S_0>0$ and $S_t\ge0$. The planner maximizes $\int_0^\infty e^{-\rho t}U(C_t)\,dt$ with $\rho>0$ and $U(C)=C^{1-\eta}/(1-\eta)$, $\eta>0$, $\eta\ne1$, or $U=\log C$, the case $\eta=1$.

**Theorem (Dasgupta and Heal 1974).** An optimal path exists. Along it $R_t>0$ for all $t$, the stock is exhausted asymptotically, and

$$
\frac{1}{F_R}\frac{d F_R}{dt}=F_K,\qquad \frac{\dot C_t}{C_t}=\frac{F_K-\rho}{\eta}.
$$

On the interior optimum, consumption tends to zero and the capital-resource ratio $K_t/R_t$ diverges as $t\to\infty$. In the constant-returns case $a+b=1$ it follows that $F_K\to0$; this is false in general under decreasing returns.

## Expansion

- Show existence by compactness of feasible paths in a weak topology and concavity of the objective, using $a>b$ to guarantee paths with positive consumption.
- Apply the current-value Hamiltonian of this problem, $U(C)+\mu_K(F(K,R)-C)-\mu_SR$ with costates $\mu_K$ of capital and $\mu_S$ of the stock, to derive the Hotelling efficiency and Keynes-Ramsey conditions.
- In the constant-returns case the Hotelling condition gives $\frac{d}{dt}\log(R_t/K_t)=-y$ with $y=F/K$. So $\dot y=-by^2$, and $R_t/K_t=y^{1/b}\to0$. Then $F_K=a(R_t/K_t)^{b}\to0$, so $F_K<\rho$ eventually and consumption declines to zero.
- In general, $\lambda=e^{-\rho t}C_t^{-\eta}F_R$ is constant by the two conditions, and $K_t$ grows at most polynomially, since $\int_0^\infty R_t\,dt\le S_0$. Let $\varepsilon>0$. At late times with $C_t\ge\varepsilon$, resource use, given by $R_t^{1-b}=bK_t^{a}e^{-\rho t}/(\lambda C_t^{\eta})$, is exponentially small, and so is output, since the resource is essential, $F(K,0)=0$. As $\dot C_t/C_t\ge-\rho/\eta$, consumption stays of order $\varepsilon$ for a further unit of time and has to come out of capital, so $K_t$ is bounded below. Then $F_K=aK_t^{a-1}R_t^{b}$ is small and $\dot C_t/C_t\le-\rho/(2\eta)$. So $C_t<\varepsilon$ from some time on.
- The capital-resource ratio diverges under decreasing returns too. Write $y=F/K$, $x=C/K$ and $k=(1-a-b)/(1-b)>0$. The two conditions give $\dot R/R=-ax/(1-b)$, $\dot y/y=kx-(1-a)y$ and $\dot x/x=x-y+(ay-\rho)/\eta$. So $R_t$ decreases, and tends to zero because its integral is finite. Where $\dot y=0$ and $y\ge\rho/a$, $x=(1-a)y/k>y$, hence $\dot x>0$ and $\ddot y>0$: $y$ has no local maximum at a level of $\rho/a$ or more. As $C_t\to0$, but $\dot C_t\ge0$ while $y\ge\rho/a$, $y$ stays below $\rho/a$ from some time on. Hence $(R_t/K_t)^{1-a}=yR_t^{1-a-b}\to0$.

## Depends on

- [Exhaustible resource extraction program](exhaustible-resource-extraction-program.md)

## Proof depends on

None.

## Related topics

- [Current-value Hamiltonian](../../climate-economy-models/current-value-hamiltonian.md), an example from a different model, one of climate and economy

## Sources

- [Dasgupta and Heal (1974), The Optimal Depletion of Exhaustible Resources, Review of Economic Studies 41, 3](https://doi.org/10.2307/2296369)
