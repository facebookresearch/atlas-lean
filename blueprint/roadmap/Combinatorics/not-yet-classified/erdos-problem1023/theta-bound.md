# Order of growth of the largest union-free family, as a statement

For $n \ge 1$, let $F(n)$
be the maximal size of a family of subsets of $\{1,\dots,n\}$ such that no set in the family is the
union of other members of the family. The statement is that $F(n) = \Theta(2^n/n^{1/2})$ as
$n \to \infty$: there are constants $c, C > 0$ with $c\,2^n/n^{1/2} \le F(n) \le C\,2^n/n^{1/2}$
for all sufficiently large $n$.

This page records the statement as a proposition. Its resolution: [Order of growth of the largest
union-free family](theta-bound-holds.md).

## Sources

- T. F. Bloom, Erdős Problem #1023, <https://www.erdosproblems.com/1023>, accessed 2026-12-08: the definition of $F(n)$, and its report that Erdős and Kleitman proved $F(n) \asymp 2^n/n^{1/2}$ in unpublished work.
