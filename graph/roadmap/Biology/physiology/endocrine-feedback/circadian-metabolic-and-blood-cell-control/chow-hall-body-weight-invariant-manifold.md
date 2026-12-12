# Chow-Hall theorem on the dynamics of human body weight

In the two-compartment model of fat and lean mass driven by energy imbalance, equilibria form the curve where expenditure equals intake; bounded trajectories converge to points of this curve that depend on initial conditions, so body composition is not uniquely determined.

Let fat mass $F$ and lean mass $L$ evolve by $\rho_F\dot F=(1-p(F,L))(I-E(F,L))$ and $\rho_L\dot L=p(F,L)(I-E(F,L))$ with energy densities $\rho_F,\rho_L>0$, constant intake $I>0$, and $C^1$ functions $E$, $p$ on $(0,\infty)^2$ with $\partial_FE>0$, $\partial_LE>0$ and $0<p<1$. Let a trajectory remain in a compact set $K\subset(0,\infty)^2$ for all $t\ge0$.

**Theorem (Chow and Hall, 2008).** Under the hypotheses above the imbalance $z=I-E(F,L)$ satisfies $\dot z=-a(F,L)\,z$ with $a=\partial_FE\,(1-p)/\rho_F+\partial_LE\,p/\rho_L\ge a_K>0$ on $K$, hence $|z(t)|\le|z(0)|e^{-a_Kt}$, and the trajectory converges to a point of

$$
\mathcal C=\{(F,L)\in(0,\infty)^2:E(F,L)=I\}
$$

that depends on the initial condition. At each point of $\mathcal C$ the linearization has eigenvalues $0$ (along $\mathcal C$) and $-a<0$ (transverse).

## Depends on

- [Settling-point model of leptin-regulated energy balance](../mathematical-homeostasis/energy-balance-models/settling-point-model-of-leptin-regulated-energy-balance.md)

## Proof depends on

- [Gronwall inequality in integral form](../../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Energy-partition model of fat and lean mass driven by the difference between intake and expenditure
2. Scalar equation for the energy imbalance along trajectories and its exponential decay on compact subsets of the open quadrant
3. Convergence to a point of the equilibrium curve depending on initial conditions, and the zero and negative eigenvalues of the linearization

## Sources

- [C. C. Chow and K. D. Hall, *The dynamics of human body weight change*, PLoS Comput. Biol. 4 (2008), e1000045](https://doi.org/10.1371/journal.pcbi.1000045)
