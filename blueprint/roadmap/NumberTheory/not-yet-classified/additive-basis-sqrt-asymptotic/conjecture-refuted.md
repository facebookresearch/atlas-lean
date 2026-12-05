# Conjecture refuted

Resolved false: The site records that Mrose (1979) disproved g(n) ~ 2 sqrt n with g(n)^2 <=
(7/2) n; the current best bound is g(n)^2 <= (3.458... + o(1)) n (Kohonen). So limsup g(n)/(2
sqrt n) <= sqrt(3.5)/2 ≈ 0.935 < 1 and the Lean Tendsto-to-1 target is false. The Lean basis
definition (A ⊆ [0,n], every m <= n equal to a + b with a, b in A) matches the source. The
database lists #791 as open, but only because of 'Estimate g(n)', which is not formalized. This
records external mathematics; no external Lean proof was replayed or imported by this migration.

## Sources

- T. F. Bloom, Erdos Problem #791 (last edited 24 Sep 2025), https://www.erdosproblems.com/791; A. Mrose, Untere Schranken fur die Reichweiten von Extremalbasen fester Ordnung, Abh. Math. Semin. Univ. Hamb. 48 (1979) 118-124, https://doi.org/10.1007/BF02941296. Moved from `OpenConjectures/NumberTheory/AdditiveBasisSqrtAsymptotic`.
