# Single sided lrv past decidable

Winning-strategy existence for single-sided `LRV[⊤, ←]` games is decidable over any
infinite data domain. More precisely, the set of codes of formulas in this fragment
that mention only environment Boolean variables and system data variables and admit a
winning system strategy is computable. The ownership restrictions include the source's
condition that no system Boolean variable occurs (§5). Each formula has finite syntax over
countable variable names; ownership is included in its code. Invalid codes are rejected.

The imported LRV syntax and semantics extend `Cslib.LTL.Formula` and
`Cslib.LTL.Word.Satisfies` via `Formula.ofLTL` and `Formula.satisfies_ofLTL`.
In `Game.HasWinningStrategy`, the environment moves first, the system sees its current
valuation, and the resulting infinite word must satisfy the formula at zero (the source's
position one) against every environment strategy. The proof reduces to decidable
single-sided games on vector addition systems with states.

## Sources

- D. Figueira, A. Majumdar and M. Praveen, "Playing with Repetitions in Data Words Using Energy Games", Logical Methods in Computer Science 16(3):1 (2020), doi:10.23638/LMCS-16(3:1)2020; arXiv:1802.07435v7, §§2–3 and 5.
