# Fixed points of a uniform family of contractions

Let $X$ and $Y$ be Banach spaces, let $C$ be a nonempty closed subset of $X$, and let $\Lambda$ be a nonempty subset of $Y$. Give both subsets their induced norm topologies. For each $\lambda\in\Lambda$, let $F_\lambda:C\to C$. Assume that $\lambda\mapsto F_\lambda(u)$ is continuous for every $u\in C$ and that there is a single $q\in[0,1)$ such that

$$\|F_\lambda(u)-F_\lambda(v)\|_X\le q\|u-v\|_X$$

for every $u,v\in C$ and $\lambda\in\Lambda$. Then each $F_\lambda$ has exactly one fixed point $p(\lambda)\in C$, and $p:\Lambda\to C$ is continuous. For every sequence $(\lambda_j)_{j\ge0}$ in $\Lambda$ converging to $\lambda\in\Lambda$ and every $u_0\in C$, the sequence defined by $u_{j+1}=F_{\lambda_j}(u_j)$ for $j\ge0$ converges in norm to $p(\lambda)$.

## Depends on

- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Fixed points of maps whose iterates have null Lipschitz constants](../../../../fixed-point-theory/exists-fixed-point-of-iterate-lipschitz.md)

## Sources

- Gerald Teschl, Ordinary Differential Equations and Dynamical Systems, American Mathematical Society, Graduate Studies in Mathematics 140 (2012), author-hosted preliminary version, §9.4, Theorem 9.11, (9.40)–(9.41), pp. 268–269.
