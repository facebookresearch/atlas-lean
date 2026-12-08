# Conjecture Strong refuted

Claimed not to hold (unrefereed): both targets are reported refuted. Sawin (arXiv preprint
2605.20579) claims to give n-point sets, n arbitrarily
large, with > n^1.014 unit-distance pairs. Pruning vertices of degree < average/2 leaves n' <= n
points (n' -> infinity) with minimum unit-distance degree >= n^0.014/... >= n'^c, so f(n') >=
n'^c for infinitely many n'. That contradicts f(n) <= n^{o(1)} (weak) and, a fortiori, eventual
f(n) <= n^{c/log log n} (strong). erdosproblems.com/92 states the disproof of #90 disproves #92.
Lean f counts, per point, the most others at one distance, so unit-distance degree is a lower
bound. No Lean proof of #92 itself. This records external mathematics; no external Lean proof
was replayed or imported by this migration. Source: Erdos Problems #92 (status disproved),
https://www.erdosproblems.com/92; W. Sawin, An explicit lower bound for the unit distance
problem, arXiv:2605.20579, https://arxiv.org/abs/2605.20579; Alon, Bloom, Gowers, Litt, Sawin,
Shankar, Tsimerman, Wang, Wood, Remarks on the disproof of the unit distance conjecture,
https://arxiv.org/abs/2605.20695. Moved from `OpenConjectures/Geometry/ErdosProblem92`.
