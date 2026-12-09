# Extinction equilibrium: existence and stability

This page concerns the equilibrium at which both prey and predators are absent in the predator–prey model with fear, prey refuge, hunting cooperation and saturating predator harvesting. It asks when that equilibrium is stable.

**Model.** Prey $N(t)\ge 0$ and predators $P(t)\ge 0$ satisfy

$$\dot N=\frac{r_0N}{1+k_1P}-r_1N-r_2(1+k_2P)N^2-\frac{\alpha\,g(P)\,NP}{a+g(P)\,N},\qquad \dot P=\frac{\alpha_1\alpha\,g(P)\,NP}{a+g(P)\,N}-d_1P-\frac{qEP}{c_1E+c_2P},$$

where $g(P)=(1-mP)(1+cP)$ combines a predator-dependent refuge ($m$) with hunting cooperation ($c$), $k_1,k_2$ measure fear, $\alpha_1\in(0,1)$ is the conversion efficiency and the last term is saturating (Michaelis–Menten) harvesting with effort $E$. All parameters are positive; the model is used on $0\le P<1/m$, where $g>0$.

Here $r_0$ is the birth rate of prey, $r_1$ its natural death rate and $r_2$ its death rate due to intraspecific competition. The parameter $k_1$ is the level of fear that reduces the prey birth rate, and $k_2$ is the level of fear that enhances intraspecific competition among prey. The parameter $\alpha$ is the rate of consumption of prey by predators, $a$ is the saturation constant of the predation term, $d_1$ is the natural death rate of predators, $q$ is the catching capability, and $c_1,c_2$ are the positive constants of the harvesting term.

The symbol $J(N,P)$ denotes the Jacobian matrix of the right-hand side $(\dot N,\dot P)$ with respect to $(N,P)$. The Jacobian eigenvalues at an equilibrium are the eigenvalues of $J$ evaluated there.

**Theorem.** The extinction equilibrium $E_0=(0,0)$ always exists, with Jacobian eigenvalues $r_0-r_1$ and $-(d_1+q/c_1)$. It is stable if $r_0<r_1$ and unstable if $r_0>r_1$.

## Depends on

None.

## Proof depends on

None.

## Expansion

At $P=0$ the fear factors equal $1$, $g(0)=1$ and the harvesting term has derivative $q/c_1$, so the Jacobian at $(N,0)$ is upper triangular; its diagonal gives the eigenvalues above.

## Sources

- Mondal B, Roy S, Ghosh U, Tiwari PK, "A systematic study of autonomous and nonautonomous predator-prey models for the combined effects of fear, refuge, cooperation and harvesting" (2022), Theorem 1(1) and its proof, <https://doi.org/10.1140/epjp/s13360-022-02915-0>, PMCID PMC9217126.
