# Permanence of the seasonally forced model

This page concerns the predator–prey model with fear, prey refuge, hunting cooperation and saturating predator harvesting when the prey birth rate, the fear levels, the refuge, the cooperation and the harvesting effort vary periodically in time. It asks when prey and predators both persist.

**Model.** Prey $N(t)\ge 0$ and predators $P(t)\ge 0$ satisfy

$$\dot N=\frac{r_0(t)N}{1+k_1(t)P}-r_1N-r_2(1+k_2(t)P)N^2-\frac{\alpha\,g(t,P)\,NP}{a+g(t,P)\,N},\qquad \dot P=\frac{\alpha_1\alpha\,g(t,P)\,NP}{a+g(t,P)\,N}-d_1P-\frac{qE(t)P}{c_1E(t)+c_2P},$$

where $g(t,P)=(1-m(t)P)(1+c(t)P)$ combines a predator-dependent refuge ($m$) with hunting cooperation ($c$), $k_1,k_2$ measure fear, $\alpha_1\in(0,1)$ is the conversion efficiency and the last term is saturating (Michaelis–Menten) harvesting with effort $E$. All parameters are positive.

Here $r_0$ is the birth rate of prey, $r_1$ its natural death rate and $r_2$ its death rate due to intraspecific competition. The parameter $k_1$ is the level of fear that reduces the prey birth rate, and $k_2$ is the level of fear that enhances intraspecific competition among prey. The parameter $\alpha$ is the rate of consumption of prey by predators, $a$ is the saturation constant of the predation term, $d_1$ is the natural death rate of predators, $q$ is the catching capability, and $c_1,c_2$ are the positive constants of the harvesting term.

The number $\omega>0$ is the common period of the time-dependent parameters. For such a parameter $f$, $f^M=\sup f$ and $f^L=\inf f$ are taken over all $t$; thus $r_0^M$ is the largest and $r_0^L$ the smallest prey birth rate, $m^L$ is the smallest refuge coefficient, and $k_1^M$, $k_2^M$, $c^M$ are the largest values of the fear levels and of the cooperation. The constants $M_1$ and $m_1$ are defined by

$$M_1=\frac{r_0^M-r_1}{r_2},\qquad m_1=\frac{\dfrac{m^Lr_0^L}{m^L+k_1^M}-r_1-\dfrac{\alpha}{m^L}\Bigl(1+\dfrac{c^M}{m^L}\Bigr)}{r_2\Bigl(1+\dfrac{k_2^M}{m^L}\Bigr)}.$$

Under the first inequality of the theorem below, $r_0^M\ge r_0^L>r_1$, so $M_1>0$ and $m_1>0$. The system is permanent when there are constants $0<\delta\le\Delta$ such that every solution with positive initial data satisfies $\delta\le\liminf N\le\limsup N\le\Delta$ and $\delta\le\liminf P\le\limsup P\le\Delta$, the limits being taken as $t\to\infty$.

**Theorem.** Let $r_0,k_1,k_2,m,c,E$ be continuous, positive, $\omega$-periodic functions, and write $f^M=\sup f$, $f^L=\inf f$. Then the system is permanent if
$$\frac{m^Lr_0^L}{m^L+k_1^M}>r_1+\frac{\alpha}{m^L}\Bigl(1+\frac{c^M}{m^L}\Bigr),\qquad \alpha_1\alpha m_1>(a+M_1)\Bigl(d_1+\frac{q}{c_1}\Bigr).$$

## Depends on

None.

## Proof depends on

None.

## Expansion

In words, the minimal fear-reduced prey birth rate (fear evaluated at the predator cap $1/m^L$) must exceed $r_1$ plus the maximal per-capita predation pressure, and predator conversion at the prey lower bound $m_1$ must exceed natural mortality plus maximal harvesting. Permanence follows from comparison with logistic equations: dropping negative terms bounds $N$ above, the refuge factor $1-mP$ caps $P$ below $1/m^L$, and bounding fear, predation and harvesting by their extreme seasonal values gives logistic lower comparison equations with positive equilibria under the stated inequalities.

## Sources

- Mondal B, Roy S, Ghosh U, Tiwari PK, "A systematic study of autonomous and nonautonomous predator-prey models for the combined effects of fear, refuge, cooperation and harvesting" (2022), Theorem 3 (permanence of the nonautonomous model (12)), <https://doi.org/10.1140/epjp/s13360-022-02915-0>, PMCID PMC9217126.
