# Conjecture holds

Resolved true: Both conjuncts hold. Kolountzakis's Theorem 2: for a B2 (Sidon) set A in {1..N}
with |A| >= N^{1/2} - l(N), l = o(N^{1/2}), and m = o(N^{1/2}), the residue counts satisfy |a(x)
- k/m| <= C N^{1/4} l^{1/2} m^{-1/2} = o(N^{1/2}) for fixed m. That is the second (Lindstrom)
conjunct with |A| ~ sqrt(N). A shift by 1 handles the Lean range {0..N}. The first conjunct (A+A
equidistributes relative to |A+A|) follows, because Sidon sums are distinct and |A+A| =
|A|(|A|+1)/2. The problem list records the sumset deduction as immediate, and Lean proofs of
both upstream statements are linked from formal-conjectures. This records external mathematics;
no external Lean proof was replayed or imported by this migration. Source: M. N. Kolountzakis,
On the uniform distribution in residue classes of dense sets of integers with distinct sums,
arXiv:math/9808061 (J. Number Theory 76 (1999)), https://arxiv.org/abs/math/9808061; Erdos
Problems #154, https://www.erdosproblems.com/154; formal-conjectures ErdosProblems/154.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/154.lean.
Moved from `OpenConjectures/NumberTheory/ErdosProblem154`.
