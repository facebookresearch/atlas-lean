# Viable and no-effort sets of the SIR model under an ICU constraint

**Setting.** Let $\gamma>0$, $0<i_M\le1$, $0<\beta_*<\beta$ and $v_M\ge0$. Consider, from initial states of the triangle $\mathbb{T}=\{(s,i)\in\mathbb{R}_+^2:s+i\le1\}$, the absolutely continuous trajectories of

- *vaccination:* $s'=-\beta si-v(t)s$, $i'=\beta si-\gamma i$, with measurable $v(t)\in[0,v_M]$;
- *transmission reduction:* $s'=-b(t)si$, $i'=b(t)si-\gamma i$, with measurable $b(t)\in[\beta_*,\beta]$.

The *viable set* is the set of initial states from which some control keeps $i(t)\le i_M$ for all $t\ge0$; the *no-effort set* is the set from which the uncontrolled trajectory ($v\equiv0$, resp. $b\equiv\beta$) does; the *maximal forward invariant set* is the set from which every control does. Write $c=\gamma/\beta$.

**Theorem.**

1. In both models the maximal forward invariant set and the no-effort set equal $\{(s,i)\in\mathbb{T}: i\le\Gamma_A(s)\}$, where $\Gamma_A(s)=i_M$ for $s\le c$ and

$$\Gamma_A(s)=\max\Big(0,\ i_M-s+c+c\log\Big(\frac{\beta s}{\gamma}\Big)\Big)\qquad(s>c).$$

2. Under transmission reduction the viable set is $\{(s,i)\in\mathbb{T}: i\le\Phi_B(s)\}$, where

$$\Phi_B(s)=\begin{cases} i_M, & s\le\gamma/\beta_*,\\ i_M-s+\dfrac{\gamma}{\beta_*}+\dfrac{\gamma}{\beta_*}\log\Big(\dfrac{\beta_* s}{\gamma}\Big), & \gamma/\beta_*<s<s_M^*,\\ 0, & \text{otherwise},\end{cases}$$

and $s_M^*$ is the root of the middle expression.

3. Under vaccination the viable set is $\{(s,i)\in\mathbb{T}: i\le\Gamma_B(s)\}$, where $\Gamma_B(s)=i_M$ for $s\le c$ and, for $s>c$, $\Gamma_B(s)$ is the solution $i>0$ of

$$s+i-c-i_M+\frac{v_M}{\beta}\log\Big(\frac{i}{i_M}\Big)-c\log\Big(\frac{\beta s}{\gamma}\Big)=0,$$

unique for $v_M>0$; for $v_M=0$ it is $\Gamma_A$.

## Sources

- Florin Avram, Lorenzo Freddi, Dan Goreac, "Optimal Control of a SIR Epidemic With ICU Constraints and Target Objectives", arXiv:2108.10589 (2021): Section 2 (definition of no-effort, all-control and feasible zones; viability theorem with the explicit boundary functions). <https://doi.org/10.48550/arXiv.2108.10589> Published version: Applied Mathematics and Computation 418 (2022) 126816, <https://doi.org/10.1016/j.amc.2021.126816>.
- Matteo Della Rossa, Lorenzo Freddi, Dan Goreac, "Optimality of vaccination for an SIR epidemic with an ICU constraint", arXiv:2407.08425 (2024): Section 2 (existence, uniqueness and first integrals of controlled trajectories), Section 3.1 (viability theorem identifying the maximal forward invariant, no-effort and viable sets). <https://doi.org/10.48550/arXiv.2407.08425> Published version: J Optim Theory Appl 204, 8 (2025), <https://doi.org/10.1007/s10957-024-02598-w>. The truncation of $\Gamma_A$ at $0$ and the case $v_M=0$ of item 3 are derived here: the source's (3.3) is not truncated, and its Theorem 3.5 (2) takes $\varphi(s)\in[0,i_M]$ to be the unique solution of (3.4).
