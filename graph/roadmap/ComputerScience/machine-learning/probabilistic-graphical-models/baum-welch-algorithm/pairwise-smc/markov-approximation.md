# Markov approximation of a stationary sequence

Let $(W_n)_{n\ge 0}$ be a stationary sequence on a nonempty finite alphabet
$A$: the distribution of each consecutive block depends only on its length.
Write $p_m(w)=\Pr((W_0,\ldots,W_{m-1})=w)$ for $w\in A^m$ and $m\ge 1$.

For an integer $k\ge 1$, its order-$k$ Markov approximation is a
homogeneous chain whose next symbol depends on the past through the last
$k$ symbols. For a history ending in $w\in A^k$ the transition probability
of $a\in A$ is

$$
Q(w,a)=
\begin{cases}
p_{k+1}(wa)/p_k(w) & p_k(w)>0,\\
1/|A| & p_k(w)=0,
\end{cases}
$$

where $wa$ appends $a$ to $w$. The uniform row specifies the transition
even for a block that never occurs in the original sequence.

## Depends on

- [Stationary block laws](../../../../../InformationTheory/not-yet-classified/part-02/stationary-entropy-rate/is-stationary-block-law.md)

## Proof depends on

None.

## Sources

- B. C. Geiger, [*A Sufficient Condition for a Unique Invariant Distribution of a Higher-Order Markov Chain*](https://arxiv.org/pdf/1611.05219v2), arXiv version 2, §2, pp. 2–4, (4)–(5) and Definition 2, (11), including the zero-probability row; published version: *Statistics & Probability Letters* 130 (2017) (not read; unverified).
