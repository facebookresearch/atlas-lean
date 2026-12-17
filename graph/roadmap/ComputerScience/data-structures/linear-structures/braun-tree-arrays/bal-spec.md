# Lemma 4.9

**Lemma 4.9** (Chapter 4, strengthened with Braunness for Exercise 11.4):
`n ≤ |xs| ∧ bal n xs = (t, zs)` implies `braun t`, `BinarySearchTree.inorder t = take n xs`,
`zs = drop n xs`, and `|t| = n`. Proved by induction on `n`. In the step,
the two recursive calls give Braun trees `l`, `r` with `|l| = (n+1)/2`
and `|r| = n - (n+1)/2`; the numNodes disjunction for `braun ⟨l; y; r⟩` is the
parity of `n + 1` (even: `|l| = |r| + 1`; odd: `|l| = |r|`). If the
left recursive call returns `[]`, `bal` returns the left tree and `[]`
without the second call.
