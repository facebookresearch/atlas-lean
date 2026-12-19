# Multinomial evolution of an inflow-free monomolecular cohort

**Proposition (continuous-rate case of Jahnke and Huisinga, Section 3.1, Proposition 1).** Consider $n\ge 1$ species, with indices $j,k\in\{1,\dots,n\}$. For $j\ne k$, let $c_{jk}:[0,\infty)\to[0,\infty)$ be the continuous conversion rate from species $j$ to species $k$. For each $j$, let $c_{j0}:[0,\infty)\to[0,\infty)$ be the continuous degradation rate from species $j$. There is no inflow. Each conversion or degradation propensity is its rate multiplied by the number of molecules of its reactant species.

Let $e_1,\dots,e_n$ be the standard basis vectors of $\mathbb R^n$. Track a cohort of $N\in\mathbb N$ members, recording only the counts in the $n$ species. Write $P(t,x)$ for the mass assigned to the count vector $x=(x_1,\dots,x_n)^T\in\mathbb N^n$, and put $P(t,x)=0$ for $x\notin\mathbb N^n$. For $t>0$ and $x\in\mathbb N^n$, the inflow-free chemical master equation is

$$\begin{aligned}
\partial_t P(t,x)={}&\sum_{k=1}^n c_{k0}(t)\bigl((x_k+1)P(t,x+e_k)-x_k P(t,x)\bigr)\\
&+\sum_{j=1}^n\sum_{\substack{1\le k\le n\\k\ne j}} c_{jk}(t)\bigl((x_j+1)P(t,x+e_j-e_k)-x_j P(t,x)\bigr).
\end{aligned}$$

Suppose that at $t=0$ the recorded counts are the first $n$ counts of a multinomial law with $N$ trials, recorded probabilities $p^0=(p_1^0,\dots,p_n^0)^T$ with $p_j^0\ge 0$ and $\sum_{j=1}^n p_j^0\le 1$, and unrecorded probability $1-\sum_{j=1}^n p_j^0$.

Define the matrix $A(t)$ by $A_{jk}(t)=c_{kj}(t)$ for $j\ne k$ and $A_{kk}(t)=-c_{k0}(t)-\sum_{\substack{1\le j\le n\\j\ne k}}c_{kj}(t)$. Let $p(t)=(p_1(t),\dots,p_n(t))^T$ solve $\dot p(t)=A(t)p(t)$ with $p(0)=p^0$, and put $q(t)=1-\sum_{j=1}^n p_j(t)$. For all $t\ge 0$, $p_j(t)\ge 0$ for each $j$ and $q(t)\ge 0$. For $x\in\mathbb N^n$ with $m=\sum_{j=1}^n x_j\le N$, define

$$P(t,x)=\frac{N!}{(N-m)!\prod_{j=1}^n x_j!}\,q(t)^{N-m}\prod_{j=1}^n p_j(t)^{x_j},$$

using $0^0=1$, and set $P(t,x)=0$ for $m>N$. This formula defines a probability distribution on $\mathbb N^n$ for every $t\ge 0$: it is the law of the first $n$ counts of a multinomial law with $N$ trials, recorded probabilities $p_j(t)$, and unrecorded probability $q(t)$. It satisfies the inflow-free chemical master equation for $t>0$ and agrees with the prescribed initial distribution at $t=0$. A degraded member enters the unrecorded cell and cannot return to a recorded species.

**Proof idea.** The nonnegative off-diagonal entries of $A(t)$ keep $p(t)$ nonnegative by the compartmental-matrix argument of Jahnke and Huisinga (2007), Section 2.1, after Eq. (6). The column sums give $\dot q(t)=\sum_{j=1}^n c_{j0}(t)p_j(t)\ge 0$, so $q(t)\ge q(0)\ge 0$. The cell probabilities sum to one, and at $t=0$ they are the prescribed ones. As in the proof of Proposition 1, differentiating the multinomial mass and substituting the equations for $\dot q(t)$ and $\dot p_j(t)$ gives the degradation and conversion terms of the master equation. A factor with exponent zero is constant, so it makes no contribution when differentiated. For $m>N$, the gain terms use only states outside the support, so both sides of the equation vanish.

## Depends on

- [Chemical master equation for stochastic reaction networks](../../stochastic-biochemical-dynamics/linear-noise-approximation/stochastic-chemical-kinetics/chemical-master-equation.md)

## Sources

- T. Jahnke and W. Huisinga, *Solving the chemical master equation for monomolecular reaction systems analytically*, J. Math. Biol. 54 (2007), 1–26. Section 2.1, Eqs. (5)–(6) and the following paragraph; Section 2.2, propensities and Eq. (8); Section 3, multinomial distribution; Section 3.1, Proposition 1, Eq. (10), footnote 1, and proof. <https://doi.org/10.1007/s00285-006-0034-x>
- J. J. Vastola, *Solving the chemical master equation for monomolecular reaction systems and beyond: a Doi–Peliti path integral view*, J. Math. Biol. 83 (2021), article 48. Section 2.2, Eq. (17) and the following paragraph on nonnegative time-dependent rates. <https://doi.org/10.1007/s00285-021-01670-7>
