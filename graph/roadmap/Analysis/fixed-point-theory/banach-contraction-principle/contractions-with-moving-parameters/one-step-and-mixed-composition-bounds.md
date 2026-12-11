# One-step and mixed composition bounds

Let $C$ be a nonempty closed subset of a Banach space and let $\Lambda$ be a subset of another Banach space. Consider self-maps $K_\lambda:C\to C$ such that $\lambda\mapsto K_\lambda(x)$ is continuous on $\Lambda$ for each fixed $x\in C$.

A **uniform one-step contraction bound** is a number $0\le\theta<1$ such that $\|K_\lambda(x)-K_\lambda(y)\|\le\theta\|x-y\|$ for every parameter and all $x,y\in C$.

A **summable mixed composition bound** consists of numbers $\theta_j\ge0$ with $\sum_{j=1}^\infty\theta_j<\infty$ such that for every $j\ge1$ and every tuple $(\lambda_1,\ldots,\lambda_j)$ the composition $K_{\lambda_j}\circ\cdots\circ K_{\lambda_1}$ is Lipschitz with constant $\theta_j$ on $C$. The parameters in a tuple need not agree. The second condition does not require $\theta_1<1$.

## Depends on

- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md)
- [Complete uniform space](../../../../Topology/uniform-spaces/complete-space.md)
- [Closed set](../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Contracting map](../contracting-with.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=280), AMS Graduate Studies in Mathematics 140, §9.4, Theorem 9.11, (9.40), p. 268, and the mixed composition hypothesis (9.42) of Theorem 9.12, p. 269.
