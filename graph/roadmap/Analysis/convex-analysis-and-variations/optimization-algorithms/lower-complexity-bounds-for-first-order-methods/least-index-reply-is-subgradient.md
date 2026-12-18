# The least-index reply is a subgradient

Let $d$ and $m$ be integers with $1\le m\le d$, let $\alpha,\gamma>0$, and let $G$ be the least-index reply map for these parameters. Define $f:\mathbb R^d\to\mathbb R$ by $f(x)=\gamma\max_{1\le j\le m}x_j+(\alpha/2)\|x\|_2^2$, where $x_j$ is the $j$th coordinate of $x$ and $\|\cdot\|_2$ is the Euclidean norm. For every $x\in\mathbb R^d$, the reply $G(x)$ belongs to the subdifferential $\partial f(x)$.

## Depends on

- [Least-index reply map for the max-quadratic witness](least-index-subgradient-oracle.md)
- [Subdifferential of a convex function](../../optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)

## Proof depends on

None.

## Sources

- Sébastien Bubeck, "Convex Optimization: Algorithms and Complexity", Foundations and Trends in Machine Learning 8(3–4), 2015, doi:10.1561/2200000050, arXiv:1405.4980v2, Section 3.5, proof of Theorem 3.13, subdifferential formula and oracle construction, pp. 280–281.
