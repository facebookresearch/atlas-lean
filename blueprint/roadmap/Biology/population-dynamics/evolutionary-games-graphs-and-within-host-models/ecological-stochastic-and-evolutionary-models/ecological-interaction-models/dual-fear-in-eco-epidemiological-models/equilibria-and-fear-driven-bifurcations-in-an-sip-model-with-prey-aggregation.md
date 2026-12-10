# Equilibria and fear-driven bifurcations in an SIP model with prey aggregation

**Model.** Susceptible prey $S$, infected prey $I$ and predators $P$ satisfy

$$\begin{aligned}
\dot S&=\frac{b_0S}{1+k_1P}\Big(1-\frac{S+I}{K}\Big)-a_0S-d_0S^rP-\frac{e_0SI}{1+k_2P},\\
\dot I&=-a_1I+\frac{e_0SI}{1+k_2P}-d_1IP,\\
\dot P&=-a_2P+d_2S^rP+d_3IP,
\end{aligned}$$

with positive parameters: prey birth rate $b_0$, carrying capacity $K$, death rates $a_0,a_1,a_2$, transmission rate $e_0$, attack rates $d_0,d_1$, conversion efficiencies $d_2,d_3$, aggregation exponent $r\in(0,1)$ (predation on $S^r$, modelling herd-like aggregation of susceptibles), and the *dual fear* parameters $k_1$ (fear-reduced prey reproduction) and $k_2$ (fear-reduced disease transmission).

**Statements.**

1. *(Well-posedness.)* Solutions with nonnegative initial data stay nonnegative; if $d_2<d_0$ and $d_3<d_1$, solutions with positive initial data are uniformly bounded.
2. *(Susceptible-only equilibrium.)* $E_1=(S_1,0,0)$ with $S_1=K(1-a_0/b_0)$ exists when $b_0>a_0$ and is locally asymptotically stable when

    $$a_1>e_0K\Big(1-\frac{a_0}{b_0}\Big)\quad\text{and}\quad a_2>d_2\Big(K-\frac{a_0K}{b_0}\Big)^{r},$$

    i.e. when neither the infection nor the predator can invade the disease-free, predator-free prey population. The predator-free state $E_2$, the infection-free state $E_3$ and the coexistence state $E_4$ are stable under Routh-Hurwitz conditions on their Jacobians; at the extinction state $E_0$ the vector field is not $C^1$: it is not differentiable at the states $(0,0,P)$ with $P\ne0$, which come arbitrarily close to $E_0$, since the aggregation term $S^r$ is not differentiable at $S=0$; so the $C^1$ linearization theorems do not apply there.

3. *(Fear-driven bifurcations.)* Vary one fear level $k$ ($k_1$ or $k_2$), the other parameters being fixed, and write $F$ for the vector field and $\lambda^3+\Psi_1\lambda^2+\Psi_2\lambda+\Psi_3$ for the characteristic polynomial of its Jacobian matrix $J$ at a coexistence equilibrium $E_4$ (all densities positive).
   - *(Saddle-node.)* Suppose that at a critical value $k^*>0$, $\det J(E_4)=0$ and $\mathrm{tr}\,J(E_4)<0$, the eigenvalue $0$ is simple ($\Psi_2\ne0$), and Sotomayor's conditions $w\cdot\partial_kF(E_4,k^*)\ne0$ and $w\cdot D^2F(E_4)(v,v)\ne0$ hold for nonzero vectors $v,w$ with $Jv=0$ and $w^{\mathsf T}J=0$. Then a saddle-node bifurcation occurs: there are a neighbourhood $U$ of $E_4$ and $\varepsilon>0$ such that for $k$ on one side of $k^*$, within $\varepsilon$ of it, $F$ has no zero in $U$, and for $k$ on the other side it has exactly two zeros in $U$, which tend to $E_4$ as $k\to k^*$.
   - *(Hopf.)* Let $E_4(k)$ be a branch of equilibria for $k$ near a critical value $k^H>0$, continuous at $k^H$, with $E_4(k^H)$ of positive densities, and let $\Psi_i(k)$ be the coefficients at $E_4(k)$. If $\Psi_1(k^H)>0$, $\Psi_3(k^H)>0$, $\Psi_1(k^H)\Psi_2(k^H)=\Psi_3(k^H)$ and $\frac{d}{dk}(\Psi_1\Psi_2-\Psi_3)(k^H)\ne0$, a Hopf bifurcation occurs: for fear levels $k$ arbitrarily close to $k^H$ the model has nonconstant periodic solutions that stay arbitrarily close to $E_4(k^H)$.

## Expansion

Nonnegativity follows because each right-hand side is proportional to its own variable. For boundedness, $Q=S+I+P$ satisfies $\dot Q\le\frac{b_0S}{1+k_1P}\big(1-\frac{S+I}{K}\big)-a_0S-a_1I-a_2P$ once conversion efficiencies are at most the attack rates, and the first term is at most $b_0K/4$ (it is negative when $S+I>K$); so $\dot Q\le b_0K/4-mQ$ with $m=\min(a_0,a_1,a_2)$, and $Q(t)\le\max\big(Q(0),\,b_0K/(4m)\big)$. At $E_1$ the Jacobian is triangular: the prey eigenvalue is $a_0-b_0<0$, the infection eigenvalue is $e_0S_1-a_1$ and the predator eigenvalue is $d_2S_1^r-a_2$, which gives the two invasion conditions. For the cubic characteristic polynomial, Routh-Hurwitz stability means $\Psi_1,\Psi_3>0$ and $\Psi_1\Psi_2>\Psi_3$; loss of the last inequality with a transversal crossing is a Hopf bifurcation, and a simple zero eigenvalue ($\Psi_3=\det(-J)=0$, $\Psi_2\ne0$) with Sotomayor's two nondegeneracy conditions gives a saddle-node by Sotomayor's theorem.

## Remarks

The source's claims beyond the statement above. "Furthermore, through numerical simulations, we demonstrate the occurrence of multiple zero-Hopf (ZH) and saddle-node transcritical (SNTC) bifurcations around the endemic steady states by varying specific key parameters across the two-parametric plane." (Antwi-Fordjour, Westmoreland and Bearden, arXiv:2308.06772v1, Abstract.)

## Sources

- Kwadwo Antwi-Fordjour, Sarah P. Westmoreland and Kendall H. Bearden, "Dual fear phenomenon in an eco-epidemiological model with prey aggregation", The European Physical Journal Plus 139 (2024), 518, <https://doi.org/10.1140/epjp/s13360-024-05324-7>; numbering as in arXiv:2308.06772: model (Section 2), Theorems 3.1, 3.2, 4.1-4.4 and 5.1-5.4.
- Lawrence Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Springer (2001), Section 4.2, Theorem 1 (Sotomayor's theorem), <https://doi.org/10.1007/978-1-4613-0003-8>.
