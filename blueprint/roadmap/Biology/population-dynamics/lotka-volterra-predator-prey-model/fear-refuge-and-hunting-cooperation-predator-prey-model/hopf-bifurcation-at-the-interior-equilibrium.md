# Hopf bifurcation at the interior equilibrium

This page concerns how a coexistence equilibrium of the fear–refuge–cooperation predator–prey model can change stability through the birth of oscillations as the prey birth rate varies. It asks what conditions the critical birth rate must meet.

**Model.** Prey $N(t)\ge 0$ and predators $P(t)\ge 0$ satisfy

$$\dot N=\frac{r_0N}{1+k_1P}-r_1N-r_2(1+k_2P)N^2-\frac{\alpha\,g(P)\,NP}{a+g(P)\,N},\qquad \dot P=\frac{\alpha_1\alpha\,g(P)\,NP}{a+g(P)\,N}-d_1P-\frac{qEP}{c_1E+c_2P},$$

where $g(P)=(1-mP)(1+cP)$ combines a predator-dependent refuge ($m$) with hunting cooperation ($c$), $k_1,k_2$ measure fear, $\alpha_1\in(0,1)$ is the conversion efficiency and the last term is saturating (Michaelis–Menten) harvesting with effort $E$. All parameters are positive; the model is used on $0\le P<1/m$, where $g>0$.

Here $r_0$ is the birth rate of prey, $r_1$ its natural death rate and $r_2$ its death rate due to intraspecific competition. The parameter $k_1$ is the level of fear that reduces the prey birth rate, and $k_2$ is the level of fear that enhances intraspecific competition among prey. The parameter $\alpha$ is the rate of consumption of prey by predators, $a$ is the saturation constant of the predation term, $d_1$ is the natural death rate of predators, $q$ is the catching capability, and $c_1,c_2$ are the positive constants of the harvesting term.

An interior equilibrium $E^*=(N^*,P^*)$ is an equilibrium with $N^*>0$ and $P^*>0$. The matrix $J(E^*)$ is the Jacobian matrix of the right-hand side $(\dot N,\dot P)$ with respect to $(N,P)$ at $E^*$, and $A_1=-\operatorname{tr}J(E^*)$, $A_2=\det J(E^*)$. With all parameters other than $r_0$ held fixed, $A_1$ and $A_2$ are functions of $r_0$; $dA_1/dr_0$ and $dA_2/dr_0$ are their derivatives, and $r_0^c$ is a critical value of $r_0$. A Hopf bifurcation at $r_0^c$ means that, as $r_0$ passes $r_0^c$, a pair of complex conjugate eigenvalues of $J(E^*)$ crosses the imaginary axis, so that $E^*$ changes stability and a periodic orbit branches off it.

**Theorem.** For an interior equilibrium $E^*$, a Hopf bifurcation in a parameter $r_0$ occurs at $r_0^c$ with $A_1(r_0^c)=0$, $A_2(r_0^c)>0$ and transversality $\big(2v^2\,dA_1/dr_0+A_1\,dA_2/dr_0\big)|_{r_0^c}\ne 0$, $v^2=A_2(r_0^c)$.

## Depends on

- [Local stability of the interior equilibrium](local-stability-of-the-interior-equilibrium.md)

## Proof depends on

None.

## Expansion

The Hopf condition comes from differentiating the real and imaginary parts of the characteristic roots $\xi$ of $\xi^2+A_1\xi+A_2=0$ at $A_1=0$; the first Lyapunov coefficient decides super- or subcriticality.

## Sources

- Mondal B, Roy S, Ghosh U, Tiwari PK, "A systematic study of autonomous and nonautonomous predator-prey models for the combined effects of fear, refuge, cooperation and harvesting" (2022), Theorem 2, <https://doi.org/10.1140/epjp/s13360-022-02915-0>, PMCID PMC9217126.
