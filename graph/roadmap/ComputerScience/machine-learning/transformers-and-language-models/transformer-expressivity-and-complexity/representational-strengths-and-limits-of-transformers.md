# Sparse averaging and triple detection separate transformers from other architectures

One self-attention layer with logarithmic embedding dimension approximates sparse averages that recurrent and fully connected networks need nearly linear size for, while exact detection of matching triples needs nearly linear size.

**Theorem (sparse averaging and triple detection).** For integers $N \ge 2$ and $q, d' \ge 1$, the $q$-sparse average $q\mathrm{SA}$ takes $X = (x_1, \dots, x_N)$ with $x_i = (z_i; S_i; i)$, $z_i$ in the unit ball of $\mathbb{R}^{d'}$ and $S_i \subseteq [N]$ of size $q$, and outputs $q\mathrm{SA}(X)_i = \frac1q \sum_{j \in S_i} z_j$; a map $f$ $\varepsilon$-approximates it if $\max_i \|f(X)_i - q\mathrm{SA}(X)_i\|_2 \le \varepsilon$ for all inputs.

1. For every $N$, every $\varepsilon \in (0,1)$, every embedding dimension $m \ge c\,(d' + q \log N)$ and precision $p \ge c \log\bigl( \frac{q}{\varepsilon} \log N \bigr)$, with $c$ a universal constant, some single-head one-layer self-attention unit $\varepsilon$-approximates $q\mathrm{SA}$.
2. There is a universal $c > 0$ such that for all sufficiently large $q$, all $N \ge 2q + 1$ and $d' \ge 1$, no one-layer single-head transformer with embedding dimension $m$ and $p$-bit precision with $m p \le c q$ is a $\frac{1}{2q}$-approximation of $q\mathrm{SA}$.
3. Let $d = d' + q + 1$ be the input dimension of a position. If $q \le N/2$, every fully connected network of the form $f(x) = g(W x)$, with the input $X$ flattened to $x \in \mathbb{R}^{N d}$, first-layer matrix $W \in \mathbb{R}^{m \times N d}$ and an arbitrary map $g : \mathbb{R}^m \to \mathbb{R}^{N d'}$, that $\frac{1}{2q}$-approximates $q\mathrm{SA}$ has $m \ge \operatorname{rank} W \ge N d'/2$. For the streaming bound, consider the following causal query task for an integer $n \ge 1$ and $N = 2n + 1$ rows. Rows $i \le n + 1$ carry a value $z_i \in [-1, 1]$ and no query, and no output is required at them. Rows $i > n + 1$ carry a query index $j_i \in \{1, \dots, n + 1\}$, and the required output at row $i$ is $z_{j_i}$; this is $q\mathrm{SA}$ with $q = d' = 1$ restricted to the suffix rows, whose index sets are the singletons $\{j_i\}$. A memory-bounded algorithm with $m$ bits of memory starts from a state $h_0 \in \{0, 1\}^m$ and for $i = 1, \dots, N$ computes $(f(X)_i, h_i) = g_i(x_i, h_{i-1})$ for arbitrary maps $g_i$. If such an algorithm, in particular a recurrent network with an $m$-bit state, satisfies $|f(X)_i - z_{j_i}| \le \varepsilon$ for every input and every row $i > n + 1$, for some $\varepsilon \in (0, 1)$, then $m \ge n = (N - 1)/2$.
4. For $M \ge 2$ let $\mathrm{Match3}(X)_i = \mathbf{1}\{ \exists j_1, j_2 : x_i + x_{j_1} + x_{j_2} \equiv 0 \pmod M \}$ on $X \in [M]^N$. There is a universal $c > 0$ such that for all sufficiently large $N$ and all $M \ge N + 1$, no one-layer transformer with $H$ heads, embedding dimension $m$ and $p$-bit precision with $m p H \le c N / \log\log N$ satisfies $f(X) = \mathrm{Match3}(X)$ for all $X \in [M]^N$.

## Expansion

The upper bound embeds each index set by near-orthogonal random vectors so that softmax attention concentrates on the $q$ targets. The lower bounds simulate the network by a communication protocol between parties holding parts of the input and invoke communication-complexity lower bounds for set disjointness and for a three-party pattern problem; the regime $M \ge N + 1$ in item 4 is needed so that the residues can encode the hard instances, since for small $M$ the task can be trivial (for $M = 1$ every output is $1$). Pages needed: the restricted-isometry embedding of sparse index sets, the attention-to-communication simulation lemma, the disjointness and pattern-matrix lower bounds, and the memory-to-communication reduction for sequential algorithms.

## Depends on

- [Single-head scaled dot-product attention](../../attention-and-low-rank-adaptation/softmax-attention-basics/attn.md)

## Proof depends on

- [Single-head scaled dot-product attention](../../attention-and-low-rank-adaptation/softmax-attention-basics/attn.md)

## Sources

- C. Sanford, D. Hsu and M. Telgarsky, *Representational strengths and limitations of transformers*, Advances in Neural Information Processing Systems 36 (NeurIPS 2023), 2023; numbering of arXiv:2306.02896v2, Theorems 2, 4, 7, 10 and 11. <https://arxiv.org/abs/2306.02896v2>
