# Common hypotheses for asynchronous stochastic approximation

Let $n\ge 1$ be an integer, let $F:\mathbb R^n\to\mathbb R^n$ have coordinate functions $F_i$, and let $(\Omega,\mathcal A,\mathbb P)$ be a probability space with an increasing sequence $(\mathcal F_t)_{t\ge 0}$ of sub-$\sigma$-algebras of $\mathcal A$. Time indices are nonnegative integers and coordinate indices $i,j$ range from $1$ to $n$. For each $i$, let $T_i$ be the possibly random infinite set of scheduled update times. Write $x(t)\in\mathbb R^n$ for the random iterate, $\alpha_i(t)\in[0,1]$ for the step size, $w_i(t)\in\mathbb R$ for the noise, and $\tau_j^i(t)\in\{0,\dots,t\}$ for the time from which update $i$ reads coordinate $j$. At unscheduled times $t\notin T_i$ take $\alpha_i(t)=0$ and $\tau_j^i(t)=t$ for every $j$. With $x^i(t)=(x_j(\tau_j^i(t)))_{j=1}^n$, the update is

$$
x_i(t+1)=(1-\alpha_i(t))x_i(t)+\alpha_i(t)\bigl(F_i(x^i(t))+w_i(t)\bigr).
$$

The common hypotheses are the conjunction of the following three conditions.

1. For every $i,j$, $\tau_j^i(t)\to\infty$ almost surely as $t\to\infty$.
2. The initial vector $x(0)$ is $\mathcal F_0$-measurable. For every $i,j,t$, $\alpha_i(t)$ and $\tau_j^i(t)$ are $\mathcal F_t$-measurable, and $w_i(t)$ is $\mathcal F_{t+1}$-measurable. The conditional mean $\mathbb E[w_i(t)\mid\mathcal F_t]$ is zero almost surely. There are finite deterministic constants $A,B$ such that for every $i,t$, almost surely,

$$
\mathbb E[w_i(t)^2\mid\mathcal F_t]\le A+B\max_{1\le j\le n}\max_{0\le s\le t}|x_j(s)|^2.
$$

3. There is a finite deterministic constant $C$ such that for every $i$, almost surely,

$$
\sum_{t=0}^{\infty}\alpha_i(t)=\infty,\qquad \sum_{t=0}^{\infty}\alpha_i(t)^2\le C.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- J. N. Tsitsiklis, "Asynchronous stochastic approximation and Q-learning", Machine Learning 16 (1994), 185–202, Section 2, iteration model and Assumptions 1–3, pp. 187–188. <https://www.mit.edu/~jnt/Papers/J052-94-jnt-q.pdf>
