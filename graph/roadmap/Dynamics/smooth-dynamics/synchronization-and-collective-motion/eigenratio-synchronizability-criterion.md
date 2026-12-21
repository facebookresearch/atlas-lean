# Eigenratio synchronizability criterion for coupled networks

On a connected undirected weighted graph with nonzero Laplacian eigenvalues $0 < \lambda_2 \le \cdots \le \lambda_N$, a coupled oscillator system with bounded master stability region $\mathcal{S} = (\alpha_1, \alpha_2)$ ($0 < \alpha_1 < \alpha_2$) admits a linearly stabilizing coupling $\sigma > 0$ if and only if $\lambda_N / \lambda_2 < \alpha_2 / \alpha_1$.

## Statement

Let $G$ be a finite connected undirected multigraph on $N \ge 2$ vertices with positive edge weights and symmetric Laplacian eigenvalues $0 = \lambda_1 < \lambda_2 \le \cdots \le \lambda_N$ (where $\lambda_2 > 0$ by connectivity). For a diffusively coupled identical oscillator network with master stability region $\mathcal{S} = \{\alpha > 0 : \Lambda(\alpha) < 0\}$:

1. (**Bounded stability zone, Type III.**) Suppose $\mathcal{S} = (\alpha_1, \alpha_2)$ with $0 < \alpha_1 < \alpha_2 < \infty$. There exists a coupling strength $\sigma > 0$ such that $\sigma \lambda_k \in \mathcal{S}$ for all transverse modes $k = 2, \dots, N$ if and only if

    $$
    \frac{\lambda_N}{\lambda_2} < \frac{\alpha_2}{\alpha_1}.
    $$

    When this inequality holds, the set of linearly stabilizing coupling strengths is the nonempty open interval $\bigl(\alpha_1 / \lambda_2,\, \alpha_2 / \lambda_N\bigr)$.

2. (**Unbounded stability zone, Type II.**) Suppose $\mathcal{S} = (\alpha_1, \infty)$ with $\alpha_1 > 0$. Then $\sigma \lambda_k \in \mathcal{S}$ for all $k = 2, \dots, N$ if and only if $\sigma > \alpha_1 / \lambda_2$, so every connected network is linearly synchronizable for sufficiently large coupling.
3. (**Disconnected obstruction.**) If $G$ is disconnected ($\lambda_2 = 0$), then $\sigma \lambda_2 = 0 \notin \mathcal{S}$ for every $\sigma > 0$ (since $\mathcal{S} \subseteq (0, \infty)$), so no positive coupling linearly stabilizes all transverse modes.

## Proof idea

For $\sigma > 0$ and $0 < \lambda_2 \le \cdots \le \lambda_N$, the simultaneous inequalities $\alpha_1 < \sigma \lambda_k < \alpha_2$ for all $k = 2, \dots, N$ are equivalent to the two endpoint inequalities $\alpha_1 < \sigma \lambda_2$ and $\sigma \lambda_N < \alpha_2$, i.e., $\alpha_1 / \lambda_2 < \sigma < \alpha_2 / \lambda_N$. Such a $\sigma > 0$ exists if and only if $\alpha_1 / \lambda_2 < \alpha_2 / \lambda_N$, which rearranges (since $\alpha_1, \lambda_2 > 0$) to $\lambda_N / \lambda_2 < \alpha_2 / \alpha_1$. The unbounded case follows from $\sigma \lambda_2 > \alpha_1$, and the disconnected case from $\lambda_2 = 0$ forcing $\sigma \lambda_2 = 0 \notin \mathcal{S}$.

## Depends on

- [Pecora–Carroll master stability function](master-stability-function.md)
- [Algebraic connectivity](../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/algebraic-connectivity.md)

## Proof depends on

- [Pecora–Carroll master stability function](master-stability-function.md)
- [$\lambda_2 > 0$ exactly for connected multigraphs](../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/algebraic-connectivity-pos-iff.md)

## Sources

- M. Barahona and L. M. Pecora, ["Synchronization in small-world systems"](https://doi.org/10.1103/PhysRevLett.89.054101), *Physical Review Letters* 89 (2002), no. 5, 054101, Equations (2)–(4).
- A. Arenas, A. Díaz-Guilera, J. Kurths, Y. Moreno, and C. Zhou, ["Synchronization in complex networks"](https://doi.org/10.1016/j.physrep.2008.09.002), *Physics Reports* 469 (2008), no. 3, 93–153, Section 3.1, Equations (14)–(15).
