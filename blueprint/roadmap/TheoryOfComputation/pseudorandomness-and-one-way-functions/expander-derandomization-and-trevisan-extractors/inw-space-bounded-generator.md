# Impagliazzo–Nisan–Wigderson expander-based space-bounded PRG

The Impagliazzo–Nisan–Wigderson (INW) generator recursively doubles output length by taking a single step on a spectral expander graph, yielding an expander-based pseudorandom generator for read-once branching programs.

## Definition

Let $b \ge 1$ be a block bit-length, let $k \ge 0$ be a recursion depth, and let $H_1, \dots, H_k$ be regular multigraphs where $H_j$ has vertex set $V_{j-1} = \{0,1\}^{s_{j-1}}$ and degree $2^{d_j}$ with neighbor map $\Gamma_j : V_{j-1} \times \{0,1\}^{d_j} \to V_{j-1}$, where $s_0 = b$ and $s_j = s_{j-1} + d_j$. The *Impagliazzo–Nisan–Wigderson generator* $\mathrm{INW}_k : \{0,1\}^{s_k} \to (\{0,1\}^b)^{2^k}$ is defined recursively by:

- $\mathrm{INW}_0(x) = x$ for $x \in \{0,1\}^b$;
- for $j \ge 1$, $x \in \{0,1\}^{s_{j-1}}$, and $y \in \{0,1\}^{d_j}$,

$$
\mathrm{INW}_j(x, y) = \bigl(\mathrm{INW}_{j-1}(x),\; \mathrm{INW}_{j-1}(\Gamma_j(x, y))\bigr).
$$

Choosing each $H_j$ to be an explicit $(2^{s_{j-1}}, 2^{d_j}, \lambda_j)$-expander with $d_j = O(\log(1/\lambda_j))$ gives total seed length $s_k = b + \sum_{j=1}^k d_j$.

## Depends on

- [Read-once branching program and space-bounded pseudorandom generator](../space-bounded-and-small-bias-generators/read-once-branching-programs-and-space-bounded-prgs.md)
- [$(N, D, \lambda)$-graph given by a rotation map](../../../GraphTheory/graph-families-and-operations/zig-zag-product-and-explicit-expanders/is-ndlambda-graph.md)

## Proof depends on

- [Read-once branching program and space-bounded pseudorandom generator](../space-bounded-and-small-bias-generators/read-once-branching-programs-and-space-bounded-prgs.md)
- [$(N, D, \lambda)$-graph given by a rotation map](../../../GraphTheory/graph-families-and-operations/zig-zag-product-and-explicit-expanders/is-ndlambda-graph.md)

## Sources

- R. Impagliazzo, N. Nisan, and A. Wigderson, "Pseudorandomness for network algorithms", *Proceedings of the 26th Annual ACM Symposium on Theory of Computing (STOC)*, pp. 356–364, 1994, Section 3, [https://doi.org/10.1145/195058.195190](https://doi.org/10.1145/195058.195190).
- S. P. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer Science 7(1–3):1–336, 2012, Chapter 4, [https://doi.org/10.1561/0400000010](https://doi.org/10.1561/0400000010).
