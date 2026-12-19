# Skiena-Sundaram reconstructing strings from substring queries

An unknown string over a k-letter alphabet can be reconstructed with about (k − 1)n adaptive queries asking whether a given word is a substring, which is optimal up to lower-order terms for the binary alphabet.

Let $x\in\Sigma^n$ be unknown with $\lvert\Sigma\rvert=k\ge2$, and suppose $n$ is known. A query is a word $w$ and its answer is whether $w$ occurs in $x$ as a contiguous substring; queries may depend on earlier answers.

**Theorem (Skiena–Sundaram, 1995).** Under the hypotheses above, $x$ can be reconstructed with at most

$$
(k-1)\,n+O(\log n)\ \text{substring queries},
$$

by extending a known substring one letter at a time to the right and then to the left. For $k=2$ this matches the information-theoretic lower bound of $n$ yes/no answers up to the additive term; the paper also analyzes non-adaptive and limited-round variants.

## Depends on

- [Occurrences of a pattern in a text](../../../../ComputerScience/string-algorithms/string-matching-problem/occurrences.md)

## Proof depends on

- [Occurrences of a pattern in a text](../../../../ComputerScience/string-algorithms/string-matching-problem/occurrences.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Substring query model and information-theoretic lower bound.
2. Adaptive algorithm extending a known substring letter by letter.
3. Query complexity analysis and non-adaptive variants.

## Sources

- [S. S. Skiena and G. Sundaram, *Reconstructing Strings from Substrings*, Journal of Computational Biology (1995)](https://doi.org/10.1089/cmb.1995.2.333)
