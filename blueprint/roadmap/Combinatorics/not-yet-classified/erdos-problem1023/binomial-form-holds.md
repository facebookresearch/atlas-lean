# Binomial Form holds

Resolved true: binomialForm follows from Kleitman's 447 bound plus the middle-layer lower bound
(SubfamilyUnionFree forbids A = union of a nonempty subfamily of other members, so an antichain
qualifies); exactAsymptotic (c = sqrt(2/pi)) and thetaBound follow from Stirling. All three
targets hold. This records external mathematics; no external Lean proof was replayed or imported
by this migration. This target holds: F(n) ~ binom(n, floor(n/2)): upper bound from Kleitman's
solution of Erdős Problem 447 (a family with no member a union of others has no A ∪ B = C),
lower bound from the middle layer; recorded at erdosproblems.com/1023 and /447. Source: Erdős
Problems #1023, https://www.erdosproblems.com/1023; Erdős Problems #447 (Kleitman [Kl71]),
https://www.erdosproblems.com/447. Moved from `OpenConjectures/Combinatorics/ErdosProblem1023`.
