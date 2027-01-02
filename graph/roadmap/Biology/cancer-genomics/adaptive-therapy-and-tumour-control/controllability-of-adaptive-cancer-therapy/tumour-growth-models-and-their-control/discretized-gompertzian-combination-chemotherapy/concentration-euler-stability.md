# Forward-Euler stability of drug concentration

Fix an elimination rate $\xi>0$, a volume $V>0$ and a step size $0<h<2/\xi$. Let $(U_s)_{s\ge 0}$ be a real sequence with $|U_s|\le B$ for some $B\in\mathbb R$ and every integer $s\ge 0$. Here $U_s$ is the amount supplied during step $s$, not an input rate. For each initial concentration $z\in\mathbb R$, define

$$C_0(z)=z,\qquad C_{s+1}(z)=C_s(z)-h\xi C_s(z)+\frac{U_s}{V}.$$

For every $z$ there is a real bound $M_z$ such that $|C_s(z)|\le M_z$ for all $s\ge 0$. With the same input sequence, the difference between trajectories from any $z,w\in\mathbb R$ satisfies

$$\lim_{s\to\infty}\bigl(C_s(z)-C_s(w)\bigr)=0.$$

## Sources

- Temitayo Ajayi, Seyedmohammadhossein Hosseinian, Andrew J. Schaefer, Clifton D. Fuller, "Combination Chemotherapy Optimization with Discrete Dosing", INFORMS Journal on Computing 36 (2024), 434–455, <https://doi.org/10.1287/ijoc.2022.0207>. Published version of arXiv:2111.02000, cited next; locators there refer to the arXiv version.
- Temitayo Ajayi, Seyedmohammadhossein Hosseinian, Andrew J. Schaefer, Clifton D. Fuller, "Combination Chemotherapy Optimization with Discrete Dosing", arXiv (2021). Section 2 (cell population dynamics, pharmacokinetics, pharmacodynamics) and the theorems of Section 3.3 (Analytical Results). <https://doi.org/10.48550/arXiv.2111.02000>
