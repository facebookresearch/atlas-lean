# Viable and no-effort sets of the SIR model under an ICU constraint

**Setting.** Normalized SIR dynamics with recovery rate $\gamma>0$ evolve in the triangle $\mathbb{T}=\{(s,i)\in\mathbb{R}_+^2:s+i\le1\}$, and the infected fraction must stay below an intensive-care capacity $i_M\in(0,1]$. Two controls are considered.

- *Vaccination:* $s'=-\beta si-v(t)s$, $i'=\beta si-\gamma i$ with measurable $v(t)\in[0,v_M]$. The page assumes $v_M>0$.
- *Transmission reduction (lockdown):* $s'=-b(t)si$, $i'=b(t)si-\gamma i$ with measurable $b(t)\in[\beta_*,\beta]$, $0<\beta_*<\beta$.

The *viable set* is the set of initial states from which some control keeps $i(t)\le i_M$ for all $t\ge0$; the *no-effort set* is the set of states from which the uncontrolled trajectory ($v\equiv0$, resp. $b\equiv\beta$) does; the *maximal forward invariant set* is the set from which every control does.

**Theorem.**

1. In both models the maximal forward invariant set equals the no-effort set $A=\{i\le\Gamma_A(s)\}$, where

$$\Gamma_A(s)=\begin{cases} i_M, & s\le\gamma/\beta,\\ i_M-s+\dfrac{\gamma}{\beta}+\dfrac{\gamma}{\beta}\log\Big(\dfrac{\beta s}{\gamma}\Big), & s>\gamma/\beta\end{cases}$$

(truncated at $0$ where this expression becomes negative).

2. Under transmission reduction the viable set is $\{i\le\Phi_B(s)\}$ with the same formula in which $\beta$ is replaced by the strongest admissible reduction $\beta_*$:

$$\Phi_B(s)=\begin{cases} i_M, & s\le\gamma/\beta_*,\\ i_M-s+\dfrac{\gamma}{\beta_*}+\dfrac{\gamma}{\beta_*}\log\Big(\dfrac{\beta_* s}{\gamma}\Big), & s\in(\gamma/\beta_*,s_M^*),\\ 0, & \text{otherwise},\end{cases}$$

where $s_M^*$ is the root of the middle expression.

3. Under vaccination the viable set is $\{i\le\Gamma_B(s)\}$ with $\Gamma_B=i_M$ on $[0,\gamma/\beta]$ and, for $s>\gamma/\beta$, $\Gamma_B(s)=\varphi(s)$, the unique solution $i\in(0,i_M]$ of

$$s+i-\frac{\gamma}{\beta}-i_M+\frac{v_M}{\beta}\log\Big(\frac{i}{i_M}\Big)-\frac{\gamma}{\beta}\log\Big(\frac{\beta s}{\gamma}\Big)=0,$$

that is, the maximal-vaccination trajectory through $(\gamma/\beta,i_M)$.

## Remarks

**The source's version.** Della Rossa, Freddi and Goreac consider "arbitrary inputs $v\in\mathcal{V}:=L^{\infty}((0,\infty);V)$ with $V:=[0,v_{M}]$ and $v_{M}\geq 0$" (Section 2). Their Theorem 3.5 states that "The maximal forward invariant set coincides with the no-effort set, i.e., $\mathcal{A}=\mathcal{A}_{0}$, and it coincides with $A:=\{(s,i)\in C\;|\;i\leq\Gamma_{A}(s)\}$, where $\Gamma_{A}(s):=\begin{cases}i_{M},\;\;\;\;&\text{if }0\leq s\leq\frac{\gamma}{\beta},\\ \frac{\gamma}{\beta}+i_{M}-s+\frac{\gamma}{\beta}\log(\frac{\beta}{\gamma}s),\;\;\;&\text{if }s>\frac{\gamma}{\beta}.\end{cases}$ (3.3)", and that "The maximal viable set $\mathcal{B}$ coincides with $B:=\{(s,i)\in C\;|\;i\leq\Gamma_{B}(s)\}$, for the function $\Gamma_{B}:[0,\infty)\to[0,i_{M}]$ given by $\Gamma_{B}(s):=\begin{cases}i_{M}&\mbox{if }0\leq s\leq\frac{\gamma}{\beta},\\ \varphi(s)&\mbox{if }s>\frac{\gamma}{\beta},\end{cases}$ where $\varphi:(\frac{\gamma}{\beta},\infty)\to[0,i_{M}]$ is implicitly defined by equation (2.3) with $v=v_{M}$ and $(s_{0},i_{0})=(\frac{\gamma}{\beta},i_{M})$, as $i=\varphi(s)$; in other words, for every $s>\frac{\gamma}{\beta}$, $i=\varphi(s)$ is the unique solution of the equation (in the unknown $i$) $F(s,i):=s+i-\frac{\gamma}{\beta}-i_{M}+\frac{v_{M}}{\beta}\log(\frac{i}{i_{M}})-\frac{\gamma}{\beta}\log(\frac{\beta s}{\gamma})=0.$ (3.4)" (Section 3.1, Theorem 3.5, items (1) and (2)).

The source takes $v_M \ge 0$ and states $\Gamma_A$ in (3.3) without truncation at 0; the statement above assumes $v_M>0$ and truncates $\Gamma_A$ at 0, as Avram, Freddi and Goreac's (2.4) does (Theorem 2.3, item 5(b)).

## Sources

- Florin Avram, Lorenzo Freddi, Dan Goreac, "Optimal Control of a SIR Epidemic With ICU Constraints and Target Objectives", arXiv:2108.10589 (2021): Section 2 (definition of no-effort, all-control and feasible zones; viability theorem with the explicit boundary functions: Theorem 2.3, item 5(b), (2.4)). <https://doi.org/10.48550/arXiv.2108.10589> Published version: Applied Mathematics and Computation 418 (2022) 126816, <https://doi.org/10.1016/j.amc.2021.126816>.
- Matteo Della Rossa, Lorenzo Freddi, Dan Goreac, "Optimality of vaccination for an SIR epidemic with an ICU constraint", arXiv:2407.08425 (2024): Section 2 (existence, uniqueness and first integrals of controlled trajectories), Section 3.1 (viability theorem identifying the maximal forward invariant, no-effort and viable sets: Theorem 3.5, (3.3) and (3.4)). Quotations are those of arXiv:2407.08425v3. <https://doi.org/10.48550/arXiv.2407.08425> Published version: J Optim Theory Appl 204, 8 (2025), <https://doi.org/10.1007/s10957-024-02598-w>.
