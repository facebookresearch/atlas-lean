# Moving iteration under summable composition bounds

Let $C$ be a nonempty closed subset of a Banach space, $\Lambda$ a subset of a Banach space and $K_\lambda:C\to C$ a family indexed by $\lambda\in\Lambda$.

Let $K_\lambda:C\to C$ depend continuously on $\lambda$ at each fixed $x$ and satisfy the summable mixed composition bound. Each $K_\lambda$ has a unique fixed point $x(\lambda)$, and this point depends continuously on $\lambda$. For every $\lambda_n\to\lambda$ in $\Lambda$ and $x_0\in C$,

$$x_{n+1}=K_{\lambda_n}(x_n)\quad\Longrightarrow\quad x_n\longrightarrow x(\lambda).$$

The Lipschitz estimate applies to products with independently chosen parameters, not just to powers of each individual map.

## Depends on

- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Summable mixed composition bound](summable-mixed-composition-bound.md)

## Proof depends on

- [Contracting blocks with independent parameters](continuity-and-contraction-of-mixed-parameter-blocks.md)
- [Continuity from comparison at one fixed point](continuity-from-comparison-at-one-fixed-point.md): restrict the continuous fixed point of the block family to diagonal parameter tuples.
- [Iteration with a convergent parameter sequence](iteration-with-a-convergent-parameter-sequence.md): for each residue $j$ modulo the chosen block length $m$, apply the moving iteration to the consecutive parameter tuples starting at $km+j$; each tuple tends to $(\lambda,\ldots,\lambda)$.
- [The fixed point of a contracting iterate](the-fixed-point-of-a-contracting-iterate.md): the fixed point for the limiting diagonal block $K_\lambda^m$ is fixed by $K_\lambda$.
- [Banach's fixed-point theorem: uniqueness](fixed-point-unique.md): any fixed point of $K_\lambda$ is fixed by its contracting iterate.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=280), AMS Graduate Studies in Mathematics 140, author’s preliminary version, §9.4, Theorem 9.12, (9.42)–(9.43) and its proof by residue classes, p. 269.
