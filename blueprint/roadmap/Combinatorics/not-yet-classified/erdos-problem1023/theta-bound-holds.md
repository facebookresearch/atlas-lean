# Theta Bound holds

Resolved true: binomialForm follows from Kleitman's 447 bound plus the middle-layer lower bound
(SubfamilyUnionFree forbids A = union of a nonempty subfamily of other members, so an antichain
qualifies); exactAsymptotic (c = sqrt(2/pi)) and thetaBound follow from Stirling. All three
targets hold. This records external mathematics; no external Lean proof was replayed or imported
by this migration. This target holds: Follows from binomialForm and binom(n, floor(n/2)) ~
sqrt(2/pi) 2^n / n^(1/2); also the Erdős–Kleitman bound recorded at erdosproblems.com/1023.

## Sources

- Erdős Problems #1023, https://www.erdosproblems.com/1023; Erdős Problems #447 (Kleitman [Kl71]), https://www.erdosproblems.com/447. Moved from `OpenConjectures/Combinatorics/ErdosProblem1023`.
