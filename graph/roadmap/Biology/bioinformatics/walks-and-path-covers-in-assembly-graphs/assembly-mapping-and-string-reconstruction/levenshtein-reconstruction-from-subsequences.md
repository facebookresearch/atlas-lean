# Levenshtein's reconstruction of sequences from subsequences

The minimum number of distinct subsequences, obtained by deleting t symbols, that guarantees unique reconstruction of an unknown sequence is one more than the largest overlap of the deletion balls of two distinct sequences.

For a sequence $x\in\Sigma^n$ over a finite alphabet with $q=\lvert\Sigma\rvert\ge2$ and $1\le t<n$, let $D_t(x)$ be the set of subsequences of length $n-t$ obtained by deleting $t$ symbols. Let $N^-_q(n,t)$ be the smallest $N$ such that any $N$ distinct elements of $D_t(x)$ determine $x$ among all sequences of length $n$.

**Theorem (Levenshtein, 2001).** Under the hypotheses above,

$$
N^-_q(n,t)=1+\max_{x\ne y\in\Sigma^n}\ \lvert D_t(x)\cap D_t(y)\rvert,
$$

If $N$ distinct outputs lie in $D_t(x)\cap D_t(y)$ for some $y\ne x$, they cannot determine $x$, and conversely; Levenshtein evaluates the maximal intersection for the deletion and insertion channels. The case $t=n$ is excluded because every sequence then has the same single output.

## Depends on

None.

## Proof depends on

- [Insertion-deletion distance and longest common subsequences](../../../../ComputerScience/string-algorithms/edit-distance-with-general-costs/indel-distance-lcs-duality.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Sequence reconstruction from distinct outputs of the t-deletion channel.
2. Equivalence with the maximal intersection of deletion balls of two distinct sequences.
3. Evaluation of the maximal intersection in the source.

## Sources

- [V. I. Levenshtein, *Efficient Reconstruction of Sequences from Their Subsequences or Supersequences*, Journal of Combinatorial Theory, Series A (2001)](https://doi.org/10.1006/jcta.2000.3081)
