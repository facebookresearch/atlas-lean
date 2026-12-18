# Parameter-dependent fixed points under summable mixed-iterate bounds

Let $X$ and $Y$ be Banach spaces, let $C$ be a nonempty closed subset of $X$, and let $\Lambda$ be a nonempty subset of $Y$. Give both subsets their induced norm topologies. Let $F_\lambda:C\to C$ for each $\lambda\in\Lambda$, with $\lambda\mapsto F_\lambda(u)$ continuous for each $u\in C$. Suppose there are nonnegative numbers $a_m$, indexed by integers $m\ge1$, with $\sum_{m=1}^\infty a_m<\infty$ such that for every $m\ge1$, every choice $\eta_1,\ldots,\eta_m\in\Lambda$, and every $u,v\in C$,

$$\|(F_{\eta_m}\circ\cdots\circ F_{\eta_1})(u)-(F_{\eta_m}\circ\cdots\circ F_{\eta_1})(v)\|_X\le a_m\|u-v\|_X.$$

Then each $F_\lambda$ has exactly one fixed point $p(\lambda)\in C$, and $p:\Lambda\to C$ is continuous. If $(\lambda_j)_{j\ge0}$ is a sequence in $\Lambda$ converging to $\lambda\in\Lambda$, then for any $u_0\in C$ the recursion $u_{j+1}=F_{\lambda_j}(u_j)$ for $j\ge0$ converges in norm to $p(\lambda)$.

## Depends on

- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Fixed points of a uniform family of contractions](uniform-contraction-with-parameters.md)

## Sources

- Gerald Teschl, Ordinary Differential Equations and Dynamical Systems, American Mathematical Society, Graduate Studies in Mathematics 140 (2012), author-hosted preliminary version, §9.4, Theorem 9.12, (9.42)–(9.43), p. 269.
