# Erdős Problem 966, as a statement

For all natural numbers $k \ge 2$ and $r \ge 2$ there is a set $A$
of natural numbers that contains no arithmetic progression of $k + 1$ distinct terms and such
that for every colouring $c$ of the natural numbers with $r$ colours there are a subset
$t \subseteq A$ that is an arithmetic progression of $k$ distinct terms and a colour $i$ with
$c(x) = i$ for every $x \in t$.

As of 7 December 2026, the Lean statement `progressionFreeRamseySet_holds` is proved in this library
(Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

## Sources

- T. F. Bloom, Erdős Problems, Problem #966, https://www.erdosproblems.com/966 (status record: teorth/erdosproblems at commit 7d339eaf336c38d06859b3eb533efacc4b9e7cc3, data/problems.yaml, lines 18157–18161, informal status "proved", last update 2026-02-25); P. Erdős, Problems and results in combinatorial number theory, Journées Arithmétiques de Bordeaux (Conf., Univ. Bordeaux, Bordeaux, 1974) (1975), 295–310, as listed at erdosproblems.com/966.
