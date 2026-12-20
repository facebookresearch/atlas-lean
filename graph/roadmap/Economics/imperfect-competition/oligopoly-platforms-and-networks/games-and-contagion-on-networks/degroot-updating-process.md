# DeGroot updating process

The DeGroot process is the linear opinion dynamics in which every agent repeatedly replaces its belief by a fixed weighted average of the current beliefs of the agents it trusts, the weights forming a row-stochastic matrix.

**Setting.** Let $N=\{1,\dots,n\}$ be a finite set of agents. A trust matrix is an $n\times n$ matrix $T=(t_{ij})$ with $t_{ij}\ge 0$ and $\sum_{j=1}^n t_{ij}=1$ for every $i$ (row-stochastic); $t_{ij}$ is the weight agent $i$ places on agent $j$.

**Definition (DeGroot updating).** Given initial beliefs $p(0)\in\mathbb R^n$, the DeGroot process is

$$
p(t+1)=T\,p(t),\qquad t=0,1,2,\dots,
$$

so that $p(t)=T^t p(0)$. The process converges from $p(0)$ if $\lim_{t\to\infty}p(t)$ exists, and reaches consensus if moreover all coordinates of the limit are equal.

**Remarks.** Each $p_i(t+1)$ is a convex combination of the entries of $p(t)$, so $\min_j p_j(t)$ is nondecreasing and $\max_j p_j(t)$ is nonincreasing in $t$. If $T$ is irreducible and aperiodic, then $T^t\to\mathbf 1\pi^{\top}$ where $\pi$ is the unique probability vector with $\pi^{\top}T=\pi^{\top}$, so every initial vector reaches consensus at $\pi^{\top}p(0)$. Vector-valued beliefs are updated coordinatewise by the same matrix.

## Depends on

None.

## Proof depends on

None.

## Sources

- DeGroot, M. H. (1974). Reaching a consensus. Journal of the American Statistical Association 69(345), 118–121. [doi:10.1080/01621459.1974.10480137](https://doi.org/10.1080/01621459.1974.10480137)
