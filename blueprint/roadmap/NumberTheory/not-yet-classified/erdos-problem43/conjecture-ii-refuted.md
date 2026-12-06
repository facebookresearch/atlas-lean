# Conjecture II refuted

Claimed not to hold (unrefereed): both parts are reported refuted, and the database status is 'disproved (Lean)'. Part I:
the solution of Problem 42 (database: solved (Lean)) gives, for each M and large N, a B of size
M with disjoint differences next to any Sidon A, in particular a maximum one (|A| = f(N)). So
binom(|B|,2) is unbounded and no constant C works. Part II: Barreto's Bose-Chowla parity
construction (checked) gives, for N = (q^2-1)/2 with q an odd prime power, |A| = |B| and
binom(|A|,2) + binom(|B|,2) >= (1 - o(1)) binom(f(N),2). That defeats every c > 0 and every o(1)
term along those N. MathlibExt Set.IsSidon is the standard definition. This records external
mathematics; no external Lean proof was replayed or imported by this migration. Source: T. F. Bloom, Erdos Problem #43 (accessed 26 Nov 2026), https://www.erdosproblems.com/43;
Erdos Problems forum thread 43 (K. Barreto), https://www.erdosproblems.com/forum/thread/43; T.
F. Bloom, Erdos Problem #42, https://www.erdosproblems.com/42. Moved from
`OpenConjectures/NumberTheory/ErdosProblem43`.
