# Well-posedness of the concentration and log-Gompertz equations

Let $D$ be a finite set of drugs and $Q$ any set of cell types. Fix a volume $V>0$, a growth rate $\Lambda>0$, elimination rates $\xi_d>0$, thresholds $c_d\in\mathbb R$, potencies $\eta_{d,q}>0$ and resistance rates $\rho_{d,q}\ge 0$ for $d\in D$ and $q\in Q$. Let $T\ge 0$. For each drug let the input rate $U_d:\mathbb R\to\mathbb R$ be continuous on $[0,T]$; it may take either sign. Choose any initial log-populations $a_q$ and log-capacities $L_q$ in $\mathbb R$. Here $P_q$ denotes the natural logarithm of the population size and $L_q$ the natural logarithm of its carrying capacity.

For each drug $d$, the concentration problem

$$C_d(0)=0,\qquad C_d'(t)=-\xi_d C_d(t)+\frac{U_d(t)}{V}$$

has a unique solution on $[0,T]$. For **every** family of solutions $(C_d)_{d\in D}$, put $E_d(t)=\max\{0,C_d(t)-c_d\}$. For each cell type $q$, the log-population problem

$$P_q(0)=a_q,\qquad P_q'(t)=\Lambda(L_q-P_q(t))-\sum_{d\in D}\eta_{d,q}e^{-\rho_{d,q}t}E_d(t)$$

also has a unique solution on $[0,T]$.

In both problems the solutions are functions $\mathbb R\to\mathbb R$. The prescribed derivative must hold within $[0,T]$ at each point of that interval, and uniqueness means agreement there only. For $T=0$ only the initial value matters. Either index set may be empty; an empty drug sum is zero.

## Sources

- Temitayo Ajayi, Seyedmohammadhossein Hosseinian, Andrew J. Schaefer, Clifton D. Fuller, "Combination Chemotherapy Optimization with Discrete Dosing", INFORMS Journal on Computing 36 (2024), 434–455, <https://doi.org/10.1287/ijoc.2022.0207>. Published version of arXiv:2111.02000, cited next; locators there refer to the arXiv version.
- Temitayo Ajayi, Seyedmohammadhossein Hosseinian, Andrew J. Schaefer, Clifton D. Fuller, "Combination Chemotherapy Optimization with Discrete Dosing", arXiv (2021). Section 2 (cell population dynamics, pharmacokinetics, pharmacodynamics) and the theorems of Section 3.3 (Analytical Results). <https://doi.org/10.48550/arXiv.2111.02000>
