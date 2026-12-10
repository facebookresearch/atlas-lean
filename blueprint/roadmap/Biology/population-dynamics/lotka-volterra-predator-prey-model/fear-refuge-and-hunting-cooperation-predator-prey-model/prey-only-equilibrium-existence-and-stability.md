# Prey-only equilibrium: existence and stability

This page concerns the equilibrium of the fear–refuge–cooperation predator–prey model at which prey persist without predators. It asks when that equilibrium exists, how it trades stability with the extinction equilibrium, and when predators can invade it.

**Model.** Prey $N(t)\ge 0$ and predators $P(t)\ge 0$ satisfy

$$\dot N=\frac{r_0N}{1+k_1P}-r_1N-r_2(1+k_2P)N^2-\frac{\alpha\,g(P)\,NP}{a+g(P)\,N},\qquad \dot P=\frac{\alpha_1\alpha\,g(P)\,NP}{a+g(P)\,N}-d_1P-\frac{qEP}{c_1E+c_2P},$$

where $g(P)=(1-mP)(1+cP)$ combines a predator-dependent refuge ($m$) with hunting cooperation ($c$), $k_1,k_2$ measure fear, $\alpha_1\in(0,1)$ is the conversion efficiency and the last term is saturating (Michaelis–Menten) harvesting with effort $E$. All parameters are positive; the model is used on $0\le P<1/m$, where $g>0$.

Here $r_0$ is the birth rate of prey, $r_1$ its natural death rate and $r_2$ its death rate due to intraspecific competition. The parameter $k_1$ is the level of fear that reduces the prey birth rate, and $k_2$ is the level of fear that enhances intraspecific competition among prey. The parameter $\alpha$ is the rate of consumption of prey by predators, $a$ is the saturation constant of the predation term, $d_1$ is the natural death rate of predators, $q$ is the catching capability, and $c_1,c_2$ are the positive constants of the harvesting term.

The symbol $J(N,P)$ denotes the Jacobian matrix of the right-hand side $(\dot N,\dot P)$ with respect to $(N,P)$. The eigenvalues at an equilibrium are the eigenvalues of $J$ evaluated there. The extinction equilibrium is $E_0=(0,0)$; it is stable if $r_0<r_1$ and unstable if $r_0>r_1$ ([Extinction equilibrium: existence and stability](extinction-equilibrium-existence-and-stability.md)). The predator invasion rate $\lambda_P$ is the eigenvalue at $E_1$ in the predator direction, given below.

**Theorem.** The prey-only equilibrium $E_1=(N_1,0)$ with $N_1=(r_0-r_1)/r_2$ exists iff $r_0>r_1$; so $E_0$ and $E_1$ exchange stability through a transcritical bifurcation at $r_0=r_1$. At $E_1$ the eigenvalues are $-(r_0-r_1)$ and the predator invasion rate $\lambda_P=\frac{\alpha_1\alpha N_1}{a+N_1}-d_1-\frac{q}{c_1}$. Hence $E_1$ is locally asymptotically stable if $\lambda_P<0$, i.e. if $(r_0-r_1)\,[c_1(d_1-\alpha\alpha_1)+q]+a r_2\,(c_1d_1+q)>0$, and unstable if $\lambda_P>0$ (the predator can invade when this inequality is strictly reversed); at $\lambda_P=0$ the linearization does not decide.

## Depends on

- [Extinction equilibrium: existence and stability](extinction-equilibrium-existence-and-stability.md)

## Proof depends on

None.

## Expansion

At $P=0$ the fear factors equal $1$, $g(0)=1$ and the harvesting term has derivative $q/c_1$, so the Jacobian at $(N,0)$ is upper triangular; its diagonal gives the eigenvalues above. Multiplying $\lambda_P<0$ by $c_1(a r_2+r_0-r_1)>0$ and using $a+N_1=(ar_2+r_0-r_1)/r_2$ yields the explicit inequality. (The paper writes the $E_1$ condition with $-q$; the sign above follows from the Jacobian, since harvesting always lowers the predator growth rate.)

## Sources

- Mondal B, Roy S, Ghosh U, Tiwari PK, "A systematic study of autonomous and nonautonomous predator-prey models for the combined effects of fear, refuge, cooperation and harvesting" (2022), Theorem 1(2) (with Theorem 1(1)) and its proof, <https://doi.org/10.1140/epjp/s13360-022-02915-0>, PMCID PMC9217126.
