# Forward-Euler stability of the log-population

Fix a growth rate $\Lambda>0$, a step size $0<h<2/\Lambda$ and a log-capacity $L\in\mathbb R$. Let $(F_s)_{s\ge 0}$ be a real forcing sequence with $|F_s|\le B$ for some $B\in\mathbb R$ and every integer $s\ge 0$. For each initial log-population $z\in\mathbb R$, define

$$P_0(z)=z,\qquad P_{s+1}(z)=P_s(z)+h\bigl(\Lambda(L-P_s(z))-F_s\bigr).$$

For every $z$ there is a real bound $M_z$ such that $|P_s(z)|\le M_z$ for all $s\ge 0$. With the same forcing sequence and log-capacity, the difference between trajectories from any $z,w\in\mathbb R$ satisfies

$$\lim_{s\to\infty}\bigl(P_s(z)-P_s(w)\bigr)=0.$$

## Sources

- Temitayo Ajayi, Seyedmohammadhossein Hosseinian, Andrew J. Schaefer, Clifton D. Fuller, "Combination Chemotherapy Optimization with Discrete Dosing", INFORMS Journal on Computing 36 (2024), 434–455, <https://doi.org/10.1287/ijoc.2022.0207>. Published version of arXiv:2111.02000, cited next; locators there refer to the arXiv version.
- Temitayo Ajayi, Seyedmohammadhossein Hosseinian, Andrew J. Schaefer, Clifton D. Fuller, "Combination Chemotherapy Optimization with Discrete Dosing", arXiv (2021). Section 2 (cell population dynamics, pharmacokinetics, pharmacodynamics) and the theorems of Section 3.3 (Analytical Results). <https://doi.org/10.48550/arXiv.2111.02000>
