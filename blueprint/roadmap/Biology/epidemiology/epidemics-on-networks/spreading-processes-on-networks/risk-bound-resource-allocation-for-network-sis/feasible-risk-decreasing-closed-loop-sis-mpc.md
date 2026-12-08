# Feasible, risk-decreasing closed-loop SIS MPC

This page concerns the closed loop for network SIS that applies the first optimal rates of the relaxed model predictive control problem at each step and then solves the problem again at the next step. It asks when the scheme stays feasible and when its risk bound decreases.

**Process.** On a graph with nodes $1,\dots,n$, the mean-field SIS probabilities $x_i\in[0,1]$ evolve, after an Euler step $h>0$, as

$$x(k+1)=[A-B(x(k))]\,x(k),\qquad A_{ii}=1-h\delta_i,\quad A_{ij}=h\beta_{ij}\ (i\ne j),\quad B_{ij}(x)=hx_i\beta_{ij},$$

where $\beta_{ij}\ge0$ is the spreading rate from node $j$ to node $i$ (positive exactly on the edges) and $\delta_i>0$ is the recovery rate of node $i$, with $h\delta_i\le1$ and $h\sum_j\beta_{ij}\le1$ for every $i$. Inequalities between vectors or matrices hold entrywise, and $M\gneqq N$ means $M\ge N$ and $M\ne N$. $C=[c_1,\dots,c_n]>0$ is a row vector of node costs and $\alpha\in(0,1]$ is a discount factor.

**Interventions and resources.** Interventions lower edge rates $\beta_{ij}$ and raise node rates $\delta_i$ monotonically in time between unmodified values $\bar\beta_{ij}$, $\underline\delta_i$ and limits $\underline\beta_{ij}>0$, $\bar\delta_i<\bar\Delta_i$ (with $h\bar\Delta_i\le1$). So $\bar A\ge A(k-1)\ge A(k)\ge\underline A$ entrywise, where $A(k)$ is $A$ with the rates in force at step $k$, and $\bar A$, $\underline A$ are $A$ with the rates $(\bar\beta_{ij},\underline\delta_i)$ and $(\underline\beta_{ij},\bar\delta_i)$. Moving from $A^1$ to $A^2\le A^1$, with rates $\beta^1_{ij},\delta^1_i$ and $\beta^2_{ij},\delta^2_i$, costs $\Gamma(A^1,A^2)=\sum_{ij}W_{ij}U_{ij}$. Here $W_{ij}\ge0$ are weights and the logarithmic effort is $U_{ij}=\log(\beta^1_{ij}/\beta^2_{ij})$ on edges and $U_{ii}=\log\frac{\bar\Delta_i-\delta^1_i}{\bar\Delta_i-\delta^2_i}$ on nodes. At most $\bar\Gamma>0$ may be spent per step.

**Planned rates.** At step $k$, with horizon $L\ge1$, the planned matrices $A(\ell|k)$, $0\le\ell<L$, come from rates $\beta_{ij}(\ell|k)$, $\delta_i(\ell|k)$ with $\beta_{ij}(\ell-1|k)\ge\beta_{ij}(\ell|k)\ge\underline\beta_{ij}$ and $\delta_i(\ell-1|k)\le\delta_i(\ell|k)\le\bar\delta_i$ (the monotone rate bounds). Step $-1$ means the rates of step $k-1$, so $A(-1|k)=A(k-1)$. Write $\Gamma(\ell|k)=\Gamma(A(\ell-1|k),A(\ell|k))$. Priority vectors are nonnegative row vectors $p(\ell|k)$, $0\le\ell\le L$, that satisfy the Bellman inequality

$$p(\ell|k)\ge C+\alpha\,p(\ell+1|k)A(\ell|k)\quad(0\le\ell<L),\qquad p(L|k)=p(L-1|k).$$

**Relaxed problem.** At step $k$, minimize $p(0|k)x(k)+\epsilon\sum_ip_i(0|k)$ ($\epsilon>0$ small) over priority vectors and rate sequences subject to the Bellman inequality, the monotone rate bounds and $\Gamma(\ell|k)\le\bar\Gamma$, $0\le\ell<L$. An optimal solution is written $p^*(\ell|k)$, $A^*(\ell|k)$, and its risk bound is $\bar R(x(k))=p^*(0|k)x(k)$.

**Closed-loop quantities.** $\rho(M)$ is the spectral radius of a matrix $M$. The scheme is recursively feasible if feasibility of the relaxed problem at one step implies its feasibility at the next step. Let

$$\mathcal A=\Big\{A:\underline A\le A\le\bar A,\ \sum_ic_i\beta_{ij}<c_j\delta_j\ \text{for all }j\Big\},$$

where $\beta_{ij}$ and $\delta_j$ are the rates of $A$. Let $\Gamma_M=\inf_{A\in\mathcal A}\Gamma(\bar A,A)$ (itself computable by an exponential cone program), and let $K=\lceil\Gamma_M/\bar\Gamma\rceil$, where $\lceil\cdot\rceil$ rounds up to an integer.

**Theorem.** Apply the first optimal rates at each step and re-solve when $x(k+1)$ is observed. If $\alpha\rho(\bar A)<1$, the scheme is recursively feasible. If moreover the set $\mathcal A$ is nonempty, then $\bar R(x(k))>\bar R(x(k+1))$ for every $x(k)\gneqq0$ and every $k\ge K$.

## Depends on

- [Spectral radius and die-out of SIS epidemics on graphs](../../../stochastic-epidemic-models/sis-extinction-times-on-finite-graphs/prob-ne-empty-le.md)

## Proof depends on

- [Bellman equation for optimal priority vectors](bellman-equation-for-optimal-priority-vectors.md)
- [Optimal SIS MPC spends the full step budget](optimal-sis-mpc-spends-the-full-step-budget.md)

## Expansion

The condition $\alpha\rho(\bar A)<1$ makes the stationary choice $p=C(I-\alpha\bar A)^{-1}$ finite and nonnegative, which keeps the problem feasible at every step. The set $\mathcal A$ consists of intervention levels under which the weighted node costs strictly contract, $C-(1-\alpha)p>0$ for $p=C(I-\alpha A)^{-1}$. Once the accumulated spending has driven $A(k)$ into $\mathcal A$, which takes at most $K$ steps, the bound strictly decreases along the closed loop.

## Sources

- Ruigang Wang, Armaghan Zafar, Ian R. Manchester, "Model Predictive Control of Spreading Processes via Sparse Resource Allocation", in 2023 American Control Conference (ACC) (2023), 4320–4325, <https://doi.org/10.23919/acc55779.2023.10155802>. Published version of arXiv:2210.15798, cited next; locators there refer to the arXiv version.
- R. Wang, A. Zafar and I. R. Manchester, "Model predictive control of spreading processes via sparse resource allocation", arXiv:2210.15798 (2022), closed-loop theorem (recursive feasibility and decreasing risk bound), Dynamic Programming Relaxation section, <https://doi.org/10.48550/arXiv.2210.15798>.
