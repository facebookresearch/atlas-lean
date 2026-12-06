# INW generator fools read-once branching programs

With expander parameter $\lambda = \varepsilon / (w n)$ at each of $k = \lceil \log_2 n \rceil$ levels, the INW generator $\varepsilon$-fools every width-$w$, length-$n$ read-once branching program with seed length $O(\log n \cdot \log(w n / \varepsilon))$.

## Statement

Let $n = 2^k \ge 1$, $w \ge 1$, and $\varepsilon \in (0, 1)$. Set the expander spectral bound at level $j \in \{1, \dots, k\}$ to $\lambda_j \le \varepsilon / (w \cdot 2^k)$ with degree $2^{d_j} = \mathrm{poly}(w n / \varepsilon)$ (so $d_j = O(\log(w n / \varepsilon))$). Then for every ordered read-once branching program $B$ of width $w$ and length $n$ over $\{0,1\}^b$,

$$
\Bigl|\Pr_{z \sim U_{s_k}}[B(\mathrm{INW}_k(z)) = 1] - \Pr_{u \sim U_{b n}}[B(u) = 1]\Bigr| \le \varepsilon,
$$

and the seed length is $s_k = b + O(\log n \cdot \log(w n / \varepsilon))$. In particular, for $b = 1$, $w = \mathrm{poly}(n)$, and $\varepsilon = 1/\mathrm{poly}(n)$, the seed length is $O(\log^2 n)$.

## Proof

Prove by induction on $j \in \{0, \dots, k\}$ that the transition-matrix discrepancy in $\ell_\infty$-operator norm satisfies

$$
\|M(\mathrm{INW}_j) - M(U_{b 2^j})\|_\infty \le w \sum_{i=1}^{j} 2^{j-i} \lambda_i.
$$

At level $j$, splitting the length-$2^j$ program into two length-$2^{j-1}$ halves $B_L$ and $B_R$, the expander mixing lemma bounds each entry of $M_L(x) M_R(\Gamma_j(x, y)) - \mathbb{E}[M_L] \mathbb{E}[M_R]$ by $\lambda_j$ per intermediate state, summing over the $w$ middle-layer states to error at most $w \lambda_j$ per step and at most $2^k \cdot (w \lambda) \le \varepsilon$ overall.

## Depends on

- [Impagliazzo–Nisan–Wigderson expander-based space-bounded PRG](inw-space-bounded-generator.md)
- [Read-once branching program and space-bounded pseudorandom generator](../space-bounded-and-small-bias-generators/read-once-branching-programs-and-space-bounded-prgs.md)

## Proof depends on

- [Impagliazzo–Nisan–Wigderson expander-based space-bounded PRG](inw-space-bounded-generator.md)
- [Expander mixing lemma](../../../GraphTheory/graph-families-and-operations/expander-graphs/expander-mixing-lemma.md)

## Background

- [Nisan's generator fools space-bounded computation](../space-bounded-and-small-bias-generators/nisan-generator-fools-space-bounded-computation.md): Nisan's pairwise-independent hash generator achieves the same $O(\log^2 n)$ seed length.

## Sources

- R. Impagliazzo, N. Nisan, and A. Wigderson, "Pseudorandomness for network algorithms", *Proceedings of the 26th Annual ACM Symposium on Theory of Computing (STOC)*, pp. 356–364, 1994, Theorem 1, [https://doi.org/10.1145/195058.195190](https://doi.org/10.1145/195058.195190).
- S. P. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer Science 7(1–3):1–336, 2012, Chapter 4, [https://doi.org/10.1561/0400000010](https://doi.org/10.1561/0400000010).
