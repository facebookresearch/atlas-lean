# Dose monotonicity for the Euler log-population

Let $D$ be a finite set of drugs and $Q$ any set of cell types. Fix a log-Gompertz model with volume $V>0$, elimination rates $\xi_d>0$, real thresholds $c_d$, growth rate $\Lambda>0$, potencies $\eta_{d,q}>0$ and resistance rates $\rho_{d,q}\ge 0$ for $d\in D$ and $q\in Q$. Let $h>0$ satisfy $\Lambda h\le 1$.

Let $K,S$ be nonnegative integers. In each scenario $0\le k<K$ and for each $q\in Q$, fix an initial log-population $a_{k,q}$ and log-capacity $L_{k,q}$ in $\mathbb R$, common to both profiles. For $i=1,2$ let $E_i:D\times\mathbb N\to\mathbb R$ be an effective-concentration profile. Define the log-populations at integer steps $s\ge 0$ by $P_{i,k,q}(0)=a_{k,q}$ and

$$P_{i,k,q}(s+1)=P_{i,k,q}(s)+h\left(\Lambda\bigl(L_{k,q}-P_{i,k,q}(s)\bigr)-\sum_{d\in D}\eta_{d,q}e^{-\rho_{d,q}sh}E_i(d,s)\right).$$

If $E_2(d,s)\le E_1(d,s)$ for every $d\in D$ and every $0\le s<S$, then for every scenario $k$ and cell type $q$,

$$P_{1,k,q}(S)\le P_{2,k,q}(S).$$

No feasibility condition or order at step $S$ is required. For $S=0$ the two values coincide. An empty drug set gives a zero sum; if $K=0$ or $Q$ is empty there are no comparisons to make.

## Sources

- Temitayo Ajayi, Seyedmohammadhossein Hosseinian, Andrew J. Schaefer, Clifton D. Fuller, "Combination Chemotherapy Optimization with Discrete Dosing", INFORMS Journal on Computing 36 (2024), 434–455, <https://doi.org/10.1287/ijoc.2022.0207>. Published version of arXiv:2111.02000, cited next; locators there refer to the arXiv version.
- Temitayo Ajayi, Seyedmohammadhossein Hosseinian, Andrew J. Schaefer, Clifton D. Fuller, "Combination Chemotherapy Optimization with Discrete Dosing", arXiv (2021). Section 2 (cell population dynamics, pharmacokinetics, pharmacodynamics) and the theorems of Section 3.3 (Analytical Results). <https://doi.org/10.48550/arXiv.2111.02000>
