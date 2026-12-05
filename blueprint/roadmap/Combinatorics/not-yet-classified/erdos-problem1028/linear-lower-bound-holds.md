# Linear Lower Bound holds

Resolved true: All four targets are established bounds on H(n), the minimum over +-1 colourings
of the pairs of {1..n} of the maximum subset imbalance. Erdos [Er63d] proved n/4 <= H(n) <<
n^{3/2}, and Erdos-Spencer [ErSp71] proved H(n) >> n^{3/2}. Lean sums f(x,y) over x<y, the
standard unordered-pair reading; with ordered pairs and asymmetric f the source formula would
make H trivially 0, so the unordered reading is the intended one. A Lean proof of the upstream
statement is also linked from formal-conjectures. This records external mathematics; no external
Lean proof was replayed or imported by this migration. This target holds: Eventually n/4 <=
H(n): Erdos [Er63d] (also implied by the n^{3/2} lower bound). Source: Erdos Problems #1028 (T.
F. Bloom), accessed 2026-11-26, https://www.erdosproblems.com/1028; formal-conjectures
ErdosProblems/1028.lean, research solved, formal_proof link to plby/lean-proofs
src/v4.29.1/ErdosProblems/Erdos1028.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1028.lean.
Moved from `OpenConjectures/Combinatorics/ErdosProblem1028`.
