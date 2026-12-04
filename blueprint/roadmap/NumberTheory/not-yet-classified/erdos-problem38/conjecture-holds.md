# Conjecture holds

Claimed to hold (unrefereed): The claimed-to-hold polarity is supported. The constructed B has O((log x)^6) counting, so
it is not a weak basis of any order (Lean ¬IsWeakAddBasis); the quantifier order (f before A, N;
every N) matches; alpha ∈ {0,1} is satisfied by choosing f = 0 there. Scope limitation: Lean
uses ¬IsWeakAddBasis (fails as soon as some natural is not a sum of at most n elements), which
is strictly weaker than the source's 'not an additive basis' (the write-up defines an asymptotic
basis: every sufficiently large integer in hB). So the Lean existential admits sets such as B =
ℕ \ {1} and may be easier than the source. The source-faithful non-basis condition would use
¬B.IsAsymptoticAddBasis; the registered weaker proposition is retained rather than silently
repaired. This records external mathematics; no external Lean proof was replayed or imported by
this migration. Source: Erdős Problems #38, https://www.erdosproblems.com/38; Erdős Problems #38
discussion thread, https://www.erdosproblems.com/forum/thread/38; A resolution of Erdős Problem
38 (38.pdf, commit bcb7d91),
https://github.com/spicylemonade/erdos-38/blob/bcb7d915ebdde042e443760d1b26c1f9fdb24a45/38.pdf.
Moved from `OpenConjectures/NumberTheory/ErdosProblem38`.
