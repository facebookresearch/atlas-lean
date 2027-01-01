# Strict decrease of optimal SIS MPC solutions

This page concerns the optimal solutions of the relaxed model predictive control problem for network SIS under a per-step resource budget. It asks how the optimal intervention matrices and priority vectors change along the planning horizon.

**Process.** On a graph with nodes $1,\dots,n$, the mean-field SIS probabilities $x_i\in[0,1]$ evolve, after an Euler step $h>0$, as

$$x(k+1)=[A-B(x(k))]\,x(k),\qquad A_{ii}=1-h\delta_i,\quad A_{ij}=h\beta_{ij}\ (i\ne j),\quad B_{ij}(x)=hx_i\beta_{ij},$$

where $\beta_{ij}\ge0$ is the spreading rate from node $j$ to node $i$ (positive exactly on the edges) and $\delta_i>0$ is the recovery rate of node $i$, with $h\delta_i\le1$ and $h\sum_j\beta_{ij}\le1$ for every $i$. Inequalities between vectors or matrices hold entrywise, and $M\gneqq N$ means $M\ge N$ and $M\ne N$. A sequence $M(\ell)$ strictly decreases in $\ell$ when $M(\ell-1)\gneqq M(\ell)$. $C=[c_1,\dots,c_n]>0$ is a row vector of node costs and $\alpha\in(0,1]$ is a discount factor.

**Interventions and resources.** Interventions lower edge rates $\beta_{ij}$ and raise node rates $\delta_i$ monotonically in time between unmodified values $\bar\beta_{ij}$, $\underline\delta_i$ and limits $\underline\beta_{ij}>0$, $\bar\delta_i<\bar\Delta_i$ (with $h\bar\Delta_i\le1$). So $\bar A\ge A(k-1)\ge A(k)\ge\underline A$ entrywise, where $A(k)$ is $A$ with the rates in force at step $k$, and $\bar A$, $\underline A$ are $A$ with the rates $(\bar\beta_{ij},\underline\delta_i)$ and $(\underline\beta_{ij},\bar\delta_i)$. Moving from $A^1$ to $A^2\le A^1$, with rates $\beta^1_{ij},\delta^1_i$ and $\beta^2_{ij},\delta^2_i$, costs $\Gamma(A^1,A^2)=\sum_{ij}W_{ij}U_{ij}$. Here $W_{ij}\ge0$ are weights and the logarithmic effort is $U_{ij}=\log(\beta^1_{ij}/\beta^2_{ij})$ on edges and $U_{ii}=\log\frac{\bar\Delta_i-\delta^1_i}{\bar\Delta_i-\delta^2_i}$ on nodes. At most $\bar\Gamma>0$ may be spent per step.

**Planned rates.** At step $k$, with horizon $L\ge1$, the planned matrices $A(\ell|k)$, $0\le\ell<L$, come from rates $\beta_{ij}(\ell|k)$, $\delta_i(\ell|k)$ with $\beta_{ij}(\ell-1|k)\ge\beta_{ij}(\ell|k)\ge\underline\beta_{ij}$ and $\delta_i(\ell-1|k)\le\delta_i(\ell|k)\le\bar\delta_i$ (the monotone rate bounds). Step $-1$ means the rates of step $k-1$, so $A(-1|k)=A(k-1)$. Write $\Gamma(\ell|k)=\Gamma(A(\ell-1|k),A(\ell|k))$. Priority vectors are nonnegative row vectors $p(\ell|k)$, $0\le\ell\le L$, that satisfy the Bellman inequality

$$p(\ell|k)\ge C+\alpha\,p(\ell+1|k)A(\ell|k)\quad(0\le\ell<L),\qquad p(L|k)=p(L-1|k).$$

**Relaxed problem.** At step $k$, minimize $p(0|k)x(k)+\epsilon\sum_ip_i(0|k)$ ($\epsilon>0$ small) over priority vectors and rate sequences subject to the Bellman inequality, the monotone rate bounds and $\Gamma(\ell|k)\le\bar\Gamma$, $0\le\ell<L$. An optimal solution is written $p^*(\ell|k)$, $A^*(\ell|k)$, with $A^*(-1|k)=A(k-1)$.

**Lemma.** For every optimal solution of the relaxed problem: if $A(k-1)\gneqq\underline A$, then $A^*(\ell|k)$ and $p^*(\ell|k)$ strictly decrease in $\ell$ until $A^*$ reaches $\underline A$.

## Depends on

None.

## Proof depends on

- [Exponential cone form of relaxed SIS MPC](exponential-cone-form-of-relaxed-sis-mpc.md)
- [Bellman equation for optimal priority vectors](bellman-equation-for-optimal-priority-vectors.md)

## Sources

- Ruigang Wang, Armaghan Zafar, Ian R. Manchester, "Model Predictive Control of Spreading Processes via Sparse Resource Allocation", in 2023 American Control Conference (ACC) (2023), 4320–4325, <https://doi.org/10.23919/acc55779.2023.10155802>. Published version of arXiv:2210.15798, cited next; locators there refer to the arXiv version.
- R. Wang, A. Zafar and I. R. Manchester, "Model predictive control of spreading processes via sparse resource allocation", arXiv:2210.15798v1 (2022), Section II-A–II-E ((1)–(9)), Section III-B, Proposition 3, <https://doi.org/10.48550/arXiv.2210.15798>.
