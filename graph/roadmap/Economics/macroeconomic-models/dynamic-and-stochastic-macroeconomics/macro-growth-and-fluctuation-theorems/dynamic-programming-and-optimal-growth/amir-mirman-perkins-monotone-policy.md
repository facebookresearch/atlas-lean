# Amir-Mirman-Perkins monotone savings without concavity

In one-sector optimal growth with an increasing but possibly nonconcave technology, strict concavity of utility alone makes optimal savings rise with wealth, by a lattice-programming argument, so every optimal wealth path is monotone.

**Setting.** Wealth $x_t\ge0$ is split into consumption $c_t=x_t-s_t$ and savings $s_t\in[0,x_t]$, with $x_{t+1}=f(s_t)$ and $x_0>0$. The planner maximizes $\sum_{t\ge0}\beta^tu(c_t)$, $\beta\in(0,1)$. Assume $u:\mathbb{R}_+\to\mathbb{R}$ is continuous, strictly increasing and strictly concave; $f:\mathbb{R}_+\to\mathbb{R}_+$ is continuous and nondecreasing with $f(0)=0$, not necessarily concave; and there is $\bar x>0$ with $f(s)<s$ for $s>\bar x$. Let $S^*(x)$ denote the set of optimal savings at wealth $x$.

**Theorem (Amir, Mirman and Perkins 1991).** $S^*(x)$ is nonempty and compact for each $x$, and

$$
x<x',\ s\in S^*(x),\ s'\in S^*(x')\ \Longrightarrow\ s\le s'.
$$

Consequently every selection of $S^*$ is nondecreasing and every optimal wealth path $(x_t)$ is monotone.

## Depends on

None.

## Proof depends on

- [Bellman fixed point and the principle of optimality](../../recursive-dynamic-programming/bellman-fixed-point-and-principle-of-optimality.md)

## Expansion

- Establish the Bellman equation $V(x)=\max_{0\le s\le x}\{u(x-s)+\beta V(f(s))\}$ with $V$ upper semicontinuous and nondecreasing on a bounded wealth interval.
- Strict concavity of $u$ gives strictly increasing differences of $u(x-s)$ in $(x,s)$; the term $\beta V(f(s))$ does not depend on $x$, and the constraint interval $[0,x]$ is ascending.
- Topkis's monotonicity theorem for strictly increasing differences yields the pairwise comparison of optimal savings.
- The comparison orders savings only at distinct wealth levels. While $x_{t+1}=x_t$ the path is constant. If the first move is upward, $x_{t+1}>x_t$, then $s_{t+1}\ge s_t$ and $x_{t+2}=f(s_{t+1})\ge f(s_t)=x_{t+1}$. After a delay at equal wealth, compare with the last date $r$ of lower wealth: savings are at least $s_r$, so the next wealth is at least $f(s_r)=x_{r+1}$, the current level. Induction, and the reversed argument for a first move downward, give a monotone path.

## Sources

- [Amir, Mirman and Perkins, One-sector nonclassical optimal growth: optimality conditions and comparative dynamics, International Economic Review 32 (1991)](https://doi.org/10.2307/2527111)
