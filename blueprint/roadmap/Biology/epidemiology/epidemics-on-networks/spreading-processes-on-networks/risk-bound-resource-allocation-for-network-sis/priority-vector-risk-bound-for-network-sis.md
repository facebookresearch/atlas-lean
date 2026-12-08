# Priority-vector risk bound for network SIS

This page concerns the mean-field SIS process on a network under interventions that lower spreading rates and raise recovery rates. It asks how a linear function of the current infection probabilities, built from priority vectors, can bound the discounted risk of an outbreak.

**Process.** On a graph with nodes $1,\dots,n$, the mean-field SIS probabilities $x_i\in[0,1]$ (the probability that node $i$ is infected) evolve, after an Euler step $h>0$, as

$$x(k+1)=[A-B(x(k))]\,x(k),\qquad A_{ii}=1-h\delta_i,\quad A_{ij}=h\beta_{ij}\ (i\ne j),\quad B_{ij}(x)=hx_i\beta_{ij},$$

where $\beta_{ij}\ge0$ is the spreading rate from node $j$ to node $i$ (positive exactly on the edges) and $\delta_i>0$ is the recovery rate of node $i$, with $h\delta_i\le1$ and $h\sum_j\beta_{ij}\le1$ for every $i$, so that $[0,1]^n$ is invariant. (The source prints the column-sum condition $h\sum_i\beta_{ij}<1$ for all $j$, which does not give invariance: for $n=3$ with $h\beta_{12}=h\beta_{13}=0.9$ and all other $\beta_{ij}=0$, $x(0)=(0,1,1)$ gives $x_1(1)=1.8$.) Inequalities between vectors or matrices hold entrywise. The risk of an outbreak $x$ is the discounted cost $R(x)=\sum_{k\ge0}\alpha^kCx(k)$ with $x(0)=x$, a row vector of node costs $C=[c_1,\dots,c_n]>0$ and a discount factor $\alpha\in(0,1]$.

**Interventions.** Interventions lower edge rates $\beta_{ij}$ and raise node rates $\delta_i$ monotonically in time between unmodified values $\bar\beta_{ij}$, $\underline\delta_i$ and limits $\underline\beta_{ij}>0$, $\bar\delta_i<\bar\Delta_i$ (with $h\bar\Delta_i\le1$), so $\bar A\ge A(k-1)\ge A(k)\ge\underline A$ entrywise. Here $A(k)$ is $A$ with the rates in force at step $k$, and $\bar A$, $\underline A$ are $A$ with the rates $(\bar\beta_{ij},\underline\delta_i)$ and $(\underline\beta_{ij},\bar\delta_i)$. At step $k$ an admissible rate sequence is a choice of planned rates $\beta_{ij}(\ell|k)$, $\delta_i(\ell|k)$, $0\le\ell<L$, with $\beta_{ij}(\ell-1|k)\ge\beta_{ij}(\ell|k)\ge\underline\beta_{ij}$ and $\delta_i(\ell-1|k)\le\delta_i(\ell|k)\le\bar\delta_i$, where step $-1$ means the rates of step $k-1$. Its matrices are $A(\ell|k)$, held at $A(L-1|k)$ for $\ell\ge L$, and the risk $R(x(k))$ is evaluated along the process run from $x(k)$ with these matrices.

**Bellman inequality.** Row vectors $p(\ell|k)$, $0\le\ell\le L$, satisfy the Bellman inequality when

$$p(\ell|k)\ge C+\alpha\,p(\ell+1|k)A(\ell|k)\quad(0\le\ell<L),\qquad p(L|k)=p(L-1|k).$$

**Theorem.** If nonnegative row vectors $p(\ell|k)$, $0\le\ell\le L$, satisfy the Bellman inequality for an admissible rate sequence, then $R(x(k))\le\bar R(x(k)):=p(0|k)x(k)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Because $B(x)\ge0$, the nonlinear trajectory is dominated entrywise by the linear positive system $\hat x(\ell+1)=A(\ell)\hat x(\ell)$ from the same start. For positive linear systems with nonnegative linear costs the cost-to-go is linear. Any $p$ satisfying the Bellman inequality is a supersolution, so $p(0)x$ bounds the cost of the linear system and therefore the risk.

## Sources

- Ruigang Wang, Armaghan Zafar, Ian R. Manchester, "Model Predictive Control of Spreading Processes via Sparse Resource Allocation", in 2023 American Control Conference (ACC) (2023), 4320–4325, <https://doi.org/10.23919/acc55779.2023.10155802>. Published version of arXiv:2210.15798, cited next; locators there refer to the arXiv version.
- R. Wang, A. Zafar and I. R. Manchester, "Model predictive control of spreading processes via sparse resource allocation", arXiv:2210.15798 (2022), Proposition 1, Dynamic Programming Relaxation section (Risk Bounds subsection), <https://doi.org/10.48550/arXiv.2210.15798>.
