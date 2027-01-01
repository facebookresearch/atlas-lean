# Termination probability of a probabilistic higher-order recursion scheme

Let $\mathcal{G}$ be a [probabilistic higher-order recursion scheme](phors-scheme.md) with start symbol $S$.
For a finite word $\pi$ of left and right choices, let $\mathcal{P}(\mathcal{G},\pi)$ denote the
[word weight](phors-word-weight.md) $\mathcal{P}(\mathcal{G},S,\pi)$ starting from the closed ground term $S$.
The *termination probability* is the probability of reaching the terminating constant $\mathtt{e}$ from $S$.
It is defined by the real sum

$$
\mathcal{P}(\mathcal{G}) = \sum_{\pi \in \{L,R\}^\ast} \mathcal{P}(\mathcal{G},\pi).
$$

The sum counts each word separately, even when different words reach the same term.

## Sources

- Naoki Kobayashi, Ugo Dal Lago and Charles Grellois, "On the Termination Problem for Probabilistic Higher-Order Recursive Programs", Logical Methods in Computer Science 16(4), Article 2, 2020, <https://doi.org/10.23638/LMCS-16(4:2)2020>; Definitions 2.1 and 2.2 in Section 2 of arXiv:1811.02133v5, <https://arxiv.org/abs/1811.02133v5>.
