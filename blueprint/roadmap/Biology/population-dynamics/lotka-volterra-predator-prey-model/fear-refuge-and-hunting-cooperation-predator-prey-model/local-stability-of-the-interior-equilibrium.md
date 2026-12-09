# Local stability of the interior equilibrium

This page concerns a coexistence equilibrium of the fear–refuge–cooperation predator–prey model, at which prey and predators are both present. It asks when that equilibrium is locally asymptotically stable and when it is unstable.

**Model.** Prey $N(t)\ge 0$ and predators $P(t)\ge 0$ satisfy

$$\dot N=\frac{r_0N}{1+k_1P}-r_1N-r_2(1+k_2P)N^2-\frac{\alpha\,g(P)\,NP}{a+g(P)\,N},\qquad \dot P=\frac{\alpha_1\alpha\,g(P)\,NP}{a+g(P)\,N}-d_1P-\frac{qEP}{c_1E+c_2P},$$

where $g(P)=(1-mP)(1+cP)$ combines a predator-dependent refuge ($m$) with hunting cooperation ($c$), $k_1,k_2$ measure fear, $\alpha_1\in(0,1)$ is the conversion efficiency and the last term is saturating (Michaelis–Menten) harvesting with effort $E$. All parameters are positive; the model is used on $0\le P<1/m$, where $g>0$.

Here $r_0$ is the birth rate of prey, $r_1$ its natural death rate and $r_2$ its death rate due to intraspecific competition. The parameter $k_1$ is the level of fear that reduces the prey birth rate, and $k_2$ is the level of fear that enhances intraspecific competition among prey. The parameter $\alpha$ is the rate of consumption of prey by predators, $a$ is the saturation constant of the predation term, $d_1$ is the natural death rate of predators, $q$ is the catching capability, and $c_1,c_2$ are the positive constants of the harvesting term.

An interior equilibrium $E^*=(N^*,P^*)$ is an equilibrium with $N^*>0$ and $P^*>0$, that is, a positive solution of

$$\frac{r_0}{1+k_1P}-r_1-r_2(1+k_2P)N-\frac{\alpha\,g(P)\,P}{a+g(P)\,N}=0,\qquad \frac{\alpha_1\alpha\,g(P)\,N}{a+g(P)\,N}-d_1-\frac{qE}{c_1E+c_2P}=0.$$

The matrix $J(E^*)$ is the Jacobian matrix of the right-hand side $(\dot N,\dot P)$ with respect to $(N,P)$, evaluated at $E^*$; $\operatorname{tr}$ and $\det$ denote its trace and determinant.

**Theorem.** An interior equilibrium $E^*$, when it exists, is locally asymptotically stable if $A_1=-\operatorname{tr}J(E^*)>0$ and $A_2=\det J(E^*)>0$, and unstable if $A_1<0$ or $A_2<0$.

## Depends on

None.

## Proof depends on

- [Routh–Hurwitz: a real 2 × 2 matrix is Hurwitz iff tr M < 0 < det M](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-hurwitz-iff-trace-neg-and-det-pos.md)

## Expansion

The interior statement is the planar Routh–Hurwitz criterion applied to the characteristic equation $\xi^2+A_1\xi+A_2=0$ of $J(E^*)$, whose roots $\xi$ are the eigenvalues of $J(E^*)$. The statement gives sufficient conditions only. At a supercritical Hopf point, such as the one the source finds at $r_0=0.4233$ for its parameter values, $A_1=0<A_2$ and $E^*$ is still asymptotically stable.

## Sources

- Mondal B, Roy S, Ghosh U, Tiwari PK, "A systematic study of autonomous and nonautonomous predator-prey models for the combined effects of fear, refuge, cooperation and harvesting" (2022), Theorem 1(3), <https://doi.org/10.1140/epjp/s13360-022-02915-0>, PMCID PMC9217126.
