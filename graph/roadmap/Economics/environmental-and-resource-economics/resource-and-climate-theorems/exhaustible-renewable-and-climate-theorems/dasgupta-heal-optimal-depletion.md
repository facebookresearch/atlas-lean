# Dasgupta-Heal optimal depletion with an essential resource

In a utilitarian capital-resource economy with Cobb-Douglas production and an essential resource, discounted optimal paths satisfy the Hotelling efficiency condition, and with positive discounting consumption eventually declines to zero.

**Setting.** Output is $F(K,R)=K^{a}R^{b}$ with $a>b>0$ and $a+b\le1$. Capital evolves by $\dot K=F(K,R)-C$ with $K_0>0$, and the stock by $\dot S=-R$ with $S_0>0$ and $S_t\ge0$. The planner maximizes $\int_0^\infty e^{-\rho t}U(C_t)\,dt$ with $\rho>0$ and $U(C)=C^{1-\eta}/(1-\eta)$, $\eta>0$, $\eta\ne1$, or $U=\log C$.

**Theorem (Dasgupta and Heal 1974).** An optimal path exists. Along it $R_t>0$ for all $t$, the stock is exhausted asymptotically, and

$$
\frac{1}{F_R}\frac{d F_R}{dt}=F_K,\qquad \frac{\dot C_t}{C_t}=\frac{F_K-\rho}{\eta}.
$$

On the interior optimum, consumption tends to zero as $t\to\infty$. The vanishing marginal product assertion $F_K\to0$ is restricted to the constant-returns case $a+b=1$ with $R_t/K_t\to0$; it is false in general under decreasing returns.

## Expansion

- Show existence by compactness of feasible paths in a weak topology and concavity of the objective, using $a>b$ to guarantee paths with positive consumption.
- Apply the current-value Hamiltonian to derive the Hotelling efficiency and Keynes-Ramsey conditions.
- Use exhaustion and essentiality, $F(K,0)=0$, to show the capital-resource ratio diverges and $F_K\to0$.
- Since $F_K<\rho$ eventually, consumption declines and converges to zero.

## Depends on

- [Exhaustible resource extraction program](exhaustible-resource-extraction-program.md)

## Proof depends on

- [Current-value Hamiltonian](../../climate-economy-models/current-value-hamiltonian.md)

## Sources

- [Dasgupta and Heal (1974), The Optimal Depletion of Exhaustible Resources, Review of Economic Studies 41, 3](https://doi.org/10.2307/2296369)
