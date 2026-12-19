# Invariant block law of the Markov approximation

Let $(W_n)_{n\ge 0}$ be a stationary sequence on a nonempty finite
alphabet $A$, and let $k\ge 1$ be an integer. Write $p_k$ for the law of
$(W_0,\ldots,W_{k-1})$ and $Q(w,a)$ for the probability of appending
$a\in A$ to $w\in A^k$ in its order-$k$ Markov approximation, with a
uniform row when $p_k(w)=0$.

Then $p_k$ is invariant for the chain of successive $k$-symbol blocks:
for each $(a_1,\ldots,a_k)\in A^k$,

$$
\sum_{a_0\in A} p_k(a_0,\ldots,a_{k-1})\,
Q((a_0,\ldots,a_{k-1}),a_k)=p_k(a_1,\ldots,a_k).
$$

For $k=1$ this says that the single-symbol law is a stationary
distribution of the one-step transition matrix. The input sequence need
not itself be Markov.

## Depends on

- [Stationary block laws](../../../../../InformationTheory/not-yet-classified/part-02/stationary-entropy-rate/is-stationary-block-law.md)
- [Markov approximation of a stationary sequence](markov-approximation.md)
- [Stochastic matrix](../../../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md) on the finite block space, after numbering its elements.
- [Stationary distribution](../../../../../Probability/markov-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)

## Proof depends on

None.

## Sources

- B. C. Geiger, [*A Sufficient Condition for a Unique Invariant Distribution of a Higher-Order Markov Chain*](https://arxiv.org/pdf/1611.05219v2), arXiv version 2, §2, pp. 3–5, (8), Definitions 1 and 2, and Lemma 1 with proof (16); published version: *Statistics & Probability Letters* 130 (2017) (not read; unverified).
