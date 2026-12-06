# Worst-case separation of equal-length words

For an integer $n \ge 1$, let

$$S(n) = \max_{w, x \in \{0, 1\}^n,\ w \ne x} \operatorname{sep}(w, x),$$

the largest value of [$\operatorname{sep}$](separating-two-words-by-a-finite-automaton.md), taken over the binary alphabet
$\{0, 1\}$, over all ordered pairs of distinct binary words of the same length $n$. For $n \ge 1$ the maximum is over a finite
nonempty set of pairs. So $S(n)$ is the least $m$ such that, for every ordered pair of distinct binary words $w \ne x$ of length
$n$, some complete deterministic finite automaton with at most $m$ states accepts $w$ and rejects $x$.

## Depends on

- [Separating two words by a finite automaton](separating-two-words-by-a-finite-automaton.md)

## Proof depends on

None.

## Sources

- E. D. Demaine, S. Eisenstat, J. Shallit and D. A. Wilson, "Remarks on separating words", *Descriptional Complexity of Formal Systems (DCFS 2011)*, Lecture Notes in Computer Science 6808, Springer, 2011, pp. 147–157, doi:10.1007/978-3-642-22600-7_12, author version arXiv:1103.4513v1: Section 1, the definition of $S(n)$ as the maximum of $\operatorname{sep}(w, x)$ over distinct words of equal length
  $n$, and Section 2, the definition of $S_k(n)$ over an alphabet of $k$ letters, here with $k = 2$.
- Z. Chase, "Separating words and trace reconstruction", *Proceedings of the 53rd Annual ACM SIGACT Symposium on Theory of Computing (STOC 2021)*, pp. 21–31, doi:10.1145/3406325.3451118, author version "A new upper bound for separating words", arXiv:2007.12097v3: Section 1, the definition of the same maximum $f(n)$ over distinct $x, y \in \{0, 1\}^n$, and Section 2, the definition of
  a deterministic finite automaton over $\{0, 1\}$.
