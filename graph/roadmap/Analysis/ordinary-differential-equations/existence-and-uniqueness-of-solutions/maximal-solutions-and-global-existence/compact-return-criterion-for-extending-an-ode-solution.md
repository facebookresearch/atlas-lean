# Compact return criterion for extending an ODE solution

Let $U\subseteq\mathbb R\times\mathbb R^n$ be open, let $f:U\to\mathbb R^n$ be continuous, and fix $(t_0,x_0)\in U$. Let $u$ solve $u'=f(t,u)$, $u(t_0)=x_0$, on an open interval $(a,b)$ containing $t_0$.

If $b$ is finite, suppose there is a compact set $C\subseteq\mathbb R^n$ with $[t_0,b]\times C\subseteq U$ and a sequence $s_j\in[t_0,b)$ such that $s_j\to b$ and $u(s_j)\in C$ for every $j$. Then $u$ extends to $(a,b+h)$ for some $h>0$.

At a finite left endpoint $a$, the corresponding hypothesis is $[a,t_0]\times C\subseteq U$ with $C$ compact and $u(s_j)\in C$ along a sequence $s_j\in(a,t_0]$ tending to $a$. In this case $u$ extends to $(a-h,b)$ for some $h>0$.

In particular, consider a maximal continuation of $u$ on $(A,B)$. If the right-hand compact return condition holds for this continuation at each finite $T$ with $t_0<T\le B$, using $T$ in place of $b$ and allowing $C$ to depend on $T$, then $B=+\infty$. Likewise, if the left-hand condition holds for this continuation at each finite $T$ with $A\le T<t_0$, using $T$ in place of $a$, then $A=-\infty$.

## Depends on

- [Classical solution of a first-order initial value problem](solution-of-a-first-order-initial-value-problem.md)
- [Extensions and maximal solutions of an ordinary differential equation](extensions-and-maximal-solutions.md)
- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md): open sets.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the times eventually lie in every open ball about the endpoint.

## Proof depends on

- [Sequences in a compact set have convergent subsequences](../../../../Topology/topological-spaces/tendsto-subseq.md)
- [Endpoint criterion for extending an ODE solution](endpoint-criterion-for-extending-an-ode-solution.md)

## Related topics

- [Solutions of locally Lipschitz ODEs that leave every compact set](ode-maximal-solution-exit-compact.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), Graduate Studies in Mathematics 140, AMS, 2012. In the author's preliminary version: §2.6, Corollary 2.15 and its proof, pp. 52–53; §2.2, (2.10), p. 36, for the initial value problem.
