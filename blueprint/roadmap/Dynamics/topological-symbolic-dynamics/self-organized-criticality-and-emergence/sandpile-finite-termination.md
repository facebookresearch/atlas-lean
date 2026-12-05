# Finite termination of legal sandpile topplings

On any finite connected undirected simple graph $G = (V, E)$ with $|V| \ge 2$ and sink $s \in V$, every legal sequence of topplings from any nonnegative chip configuration $c : V \setminus \{s\} \to \mathbb{Z}_{\ge 0}$ terminates in finitely many steps at a stable configuration.

## Statement

Let $G = (V, E)$ be a finite connected undirected simple graph with $|V| \ge 2$, sink $s \in V$, non-sink vertex set $\tilde{V} = V \setminus \{s\}$, and reduced Laplacian $\Delta_s \in \mathbb{Z}^{\tilde{V} \times \tilde{V}}$. Then:

1. $\Delta_s$ is symmetric positive definite, invertible over $\mathbb{R}$, and its inverse $\Delta_s^{-1}$ is entrywise nonnegative with strictly positive diagonal ($(\Delta_s^{-1})_{vv} > 0$ for all $v \in \tilde{V}$); specifically, $(\Delta_s^{-1})_{uv} > 0$ if and only if $u$ and $v$ lie in the same connected component of $G - s$.
2. For every nonnegative chip configuration $c : \tilde{V} \to \mathbb{Z}_{\ge 0}$, every legal sequence of topplings $(v_1, \dots, v_k)$ from $c$ has length bounded uniformly by

    $$
    k \le \left\lfloor \mathbf{1}^\top \Delta_s^{-1} c \right\rfloor < \infty.
    $$

Hence every maximal legal toppling sequence terminates in finitely many steps at a stable configuration.

## Proof idea

Because $G$ is connected, $\Delta_s$ is weakly diagonally dominant with positive diagonal, nonpositive off-diagonal entries, and strict diagonal dominance at every neighbor of $s$, and every non-sink vertex has a path inside its component of $G - s$ to a neighbor of $s$. Hence $\Delta_s$ is a symmetric positive-definite nonsingular $M$-matrix whose inverse satisfies $\Delta_s^{-1} \ge 0$ entrywise, with $(\Delta_s^{-1})_{uv} > 0$ iff $u$ and $v$ belong to the same connected component of $G - s$ (indeed, $(\Delta_s^{-1})_{uv}$ equals the expected visits to $v$ by a simple random walk started at $u$ before hitting $s$, divided by $\deg_G(v)$). Define the real potential $\Phi(c) = \mathbf{1}^\top \Delta_s^{-1} c$. For any nonnegative configuration $c \ge 0$, $\Phi(c) \ge 0$, and each legal toppling $c \mapsto c' = c - \Delta_s e_v$ preserves nonnegativity ($c' \ge 0$) while changing $\Phi$ by

$$
\Phi(c') - \Phi(c) = -\mathbf{1}^\top \Delta_s^{-1} (\Delta_s e_v) = -\mathbf{1}^\top e_v = -1.
$$

Thus after $k$ legal topplings, $0 \le \Phi(c_k) = \Phi(c) - k$, forcing $k \le \lfloor \Phi(c) \rfloor$.

## Depends on

- [Abelian sandpile model on a finite graph with sink](abelian-sandpile-model-on-a-finite-graph.md)

## Proof depends on

- [Abelian sandpile model on a finite graph with sink](abelian-sandpile-model-on-a-finite-graph.md)
- [The grounded weighted Laplacian of an arc network is positive definite](../../../GraphTheory/algebraic-graph-theory/part-01/graph-laplacians-and-cheeger-s-inequality/grounded-weighted-laplacian-pos-def.md)

## Sources

- C. J. Klivans, [*The Mathematics of Chip-Firing*](https://doi.org/10.1201/9781315152080), CRC Press, 2018, Chapter 2, Proposition 2.5.2 (termination of chip-firing with a sink).
- R. Cori and D. Rossin, ["On the sandpile group of dual graphs"](https://doi.org/10.1006/eujc.1999.0366), *European Journal of Combinatorics* 21 (2000), no. 4, 447–459, Lemma 1.
