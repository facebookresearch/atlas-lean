# Moving-parameter iteration with summable composition bounds

Let $C$ be a nonempty closed subset of a Banach space $X$, let $\Lambda$ be a nonempty subset of a Banach space $E$, and let $A_\lambda:C\to C$ for $\lambda\in\Lambda$. For each $u\in C$, assume $\lambda\mapsto A_\lambda u$ is continuous for the induced norm topologies. Suppose there are nonnegative numbers $b_n$, indexed by integers $n\ge1$, with $\sum_{n=1}^{\infty}b_n<\infty$, such that every composition $B=A_{\eta_n}\circ\cdots\circ A_{\eta_1}$ with $\eta_1,\ldots,\eta_n\in\Lambda$ satisfies $\|Bu-Bv\|_X\le b_n\|u-v\|_X$ for all $u,v\in C$. For every sequence $\lambda_j\to\lambda$ in $\Lambda$ and every $u_0\in C$, the iterates $u_{j+1}=A_{\lambda_j}u_j$ for integers $j\ge0$ converge in $X$ to the unique $u\in C$ satisfying $A_\lambda u=u$.

## Depends on

- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Iteration of uniform contractions along a convergent parameter sequence](moving-parameter-contraction-iteration.md)

## Sources

- Gerald Teschl, Ordinary Differential Equations and Dynamical Systems, American Mathematical Society, Graduate Studies in Mathematics 140 (2012), author-hosted preliminary version, https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf, §9.4, Theorem 9.12, p. 269, convergence assertion (9.43).
