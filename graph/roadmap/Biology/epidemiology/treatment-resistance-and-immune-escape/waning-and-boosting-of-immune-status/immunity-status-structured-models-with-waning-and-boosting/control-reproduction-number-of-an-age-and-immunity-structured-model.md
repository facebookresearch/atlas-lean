# Control reproduction number of an age- and immunity-structured model

**Model.** Split the population into age groups $n=1,\dots,N$ (aging rates $\tau_n$; death rates $\mu_n$; fertilities $f_n$; per-capita contact rates $A_n$) and immune classes $i=1,\dots,5$: naive, some immunity, moderate immunity, recently vaccinated, fully immune. Susceptibles $S_{in}$ ($i\le5$) and infecteds $I_{jn}$ ($j\le4$) satisfy

$$\begin{aligned}
S_{in}'&=\tau_{n-1}S_{i,n-1}-(\tau_n+\mu_n+\Lambda_{in}+\omega_{in}+\rho_{in})S_{in}+\omega_{i+1,n}S_{i+1,n}+[\text{primary vaccination into } i=4],\\
S_{5n}'&=\tau_{n-1}S_{5,n-1}-(\tau_n+\mu_n+\omega_{5n})S_{5n}+\textstyle\sum_{j=1}^4\gamma_{jn}I_{jn}+\sum_{j=2}^4\rho_{jn}S_{jn},\\
I_{jn}'&=\tau_{n-1}I_{j,n-1}-(\tau_n+\mu_n+\gamma_{jn})I_{jn}+\Lambda_{jn}S_{jn},
\end{aligned}$$

where immunity wanes $i+1\to i$ at rates $\omega_{i+1,n}$, primary vaccination moves $S_{1n}\to S_{4n}$ at rate $\rho_{1n}$, boosters move $S_{jn}\to S_{5n}$ at rates $\rho_{jn}$, recovery leads to full immunity, births enter $S_{11}$, and the $n=1$ equations have no aging inflow (biological models typically take $\tau_N = 0$, $\omega_{1n} = 0$, and all rates nonnegative, though the algebraic theorem below needs only the weaker sign conditions stated next). Under proportionate mixing the force of infection on class $(i,k)$ is $\Lambda_{ik}=\alpha_{ik}A_k\lambda(t)$ with susceptibility $\alpha_{ik}$ and

$$\lambda(t)=\frac{\sum_{j=1}^4\sum_{m=1}^NA_m\beta_{jm}I_{jm}(t)}{\sum_{m=1}^NA_mP_m},$$

where $\beta_{jm}$ is the infectivity of $I_{jm}$ and $P_m$ the size of age group $m$.

**Theorem.** Let $\tilde T_{jm}$ and $\tilde P_m$ be the sizes of class $(j,m)$ and age group $m$ at the disease-free equilibrium, and set

$$d_{jm}=\frac{1}{\tau_m+\mu_m+\gamma_{jm}},\qquad \pi_{jm}=\tau_md_{jm},\qquad \tilde c_{jm}=\frac{A_m\tilde T_{jm}}{\sum_{r=1}^NA_r\tilde P_r}.$$

Then the control reproduction number is

$$\mathcal R_v=\sum_{j=1}^{4}\sum_{k=1}^{N}\sum_{m=k}^{N}\alpha_{jk}A_k\,\tilde c_{jm}\,\beta_{jm}\,d_{jm}\Big(\prod_{s=k}^{m-1}\pi_{js}\Big)\frac{\tilde T_{jk}}{\tilde T_{jm}} .$$

Here $\mathcal R_v=\rho(FV^{-1})$ is the spectral radius of the next-generation matrix of the infected equations at the disease-free equilibrium, with $F$ the matrix of new infections and $V$ the matrix of removal and aging. Aging rates $\tau_n$, contact rates $A_n$, susceptibilities $\alpha_{jk}$, infectivities $\beta_{jm}$ and equilibrium class sizes $\tilde T_{in}$ are nonnegative (the remaining rates $\mu, f, \gamma, \omega, \rho$ are arbitrary reals, and neither $\tau_N = 0$ nor $\omega_{1n} = 0$ is required, so the factors $\pi_{js}$ need not lie in $[0, 1]$ outside the nonnegative biological regime); every infected exit rate $\tau_m+\mu_m+\gamma_{jm}$ and the sum $\sum_rA_r\tilde P_r$ are positive, and $\tilde c_{jm}/\tilde T_{jm}$ stands for $A_m/\sum_rA_r\tilde P_r$, so the terms of a class that is empty at the disease-free equilibrium ($\tilde T_{jk}=0$) vanish. If moreover there is no vaccination ($\rho_{in}\equiv0$) and every non-naive susceptible class has a positive exit rate $\tau_n+\mu_n+\omega_{in}>0$ ($2\le i\le5$), then only the naive class is populated at the disease-free equilibrium, and $\mathcal R_v$ equals the basic reproduction number $\mathcal R_0=\rho(F_1V_1^{-1})$ of the naive-only subsystem ($F_1$, $V_1$ the blocks of $F$ and $V$ for $j=1$), which is the same sum restricted to $j=1$.

## Sources

- R. M. Carlsson, L. M. Childs, Z. Feng, J. W. Glasser, J. M. Heffernan, J. Li, G. Röst, "Modeling the waning and boosting of immunity from infection or vaccination", Journal of Theoretical Biology (2020), Section 2.1 (Eqs. (2)–(7)), Section 2.2 (Eq. (8)), Section 3.2 (Eqs. (10)–(15), Theorem 1) and Appendix B (Eq. (B.1)), <https://doi.org/10.1016/j.jtbi.2020.110265>, PMCID PMC9108945.
