# DeGroot updating process

The DeGroot process is the linear opinion dynamics in which every agent repeatedly replaces its belief by a fixed weighted average of the current beliefs of the agents it trusts, the weights forming a row-stochastic matrix. The lowest belief never falls and the highest never rises.

**Setting.** Let $N=\{1,\dots,n\}$ be a finite nonempty set of agents. A trust matrix is an $n\times n$ matrix $T=(t_{ij})$ with $t_{ij}\ge 0$ and $\sum_{j=1}^n t_{ij}=1$ for every $i$ (row-stochastic); $t_{ij}$ is the weight agent $i$ places on agent $j$.

**The process.** Given initial beliefs $p(0)\in\mathbb R^n$, take the [DeGroot opinion dynamics](../../../../Dynamics/topological-symbolic-dynamics/opinion-and-coordination-dynamics/de-groot/degroot-opinion.md) with matrix $T$:

$$
p(t+1)=T\,p(t),\qquad t=0,1,2,\dots,
$$

so that $p(t)=T^t p(0)$. The process converges from $p(0)$ if $\lim_{t\to\infty}p(t)$ exists, and reaches consensus if moreover all coordinates of the limit are equal.

**Proposition (extremes).** $\min_j p_j(t)$ is nondecreasing and $\max_j p_j(t)$ is nonincreasing in $t$.

**Proof.** Each $p_i(t+1)$ is a convex combination of the entries of $p(t)$.

**Remarks.** If $T$ is irreducible and aperiodic, then $T^t\to\mathbf 1\pi^{\top}$ where $\pi$ is the unique probability vector with $\pi^{\top}T=\pi^{\top}$, so every initial vector [reaches consensus](../../../../Dynamics/topological-symbolic-dynamics/opinion-and-coordination-dynamics/de-groot/exists-tendsto-degroot-opinion-consensus.md) at $\pi^{\top}p(0)$. Vector-valued beliefs are updated coordinatewise by the same matrix.

## Depends on

- [DeGroot opinion dynamics](../../../../Dynamics/topological-symbolic-dynamics/opinion-and-coordination-dynamics/de-groot/degroot-opinion.md)

## Proof depends on

- [DeGroot opinions converge to consensus](../../../../Dynamics/topological-symbolic-dynamics/opinion-and-coordination-dynamics/de-groot/exists-tendsto-degroot-opinion-consensus.md)

## Sources

- DeGroot, M. H. (1974). Reaching a consensus. Journal of the American Statistical Association 69(345), 118–121. [doi:10.1080/01621459.1974.10480137](https://doi.org/10.1080/01621459.1974.10480137)
