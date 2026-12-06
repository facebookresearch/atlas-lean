# Semantics Laws

The clauses of the finite-word semantics, for a word `w` with positions `0, …, n` and a
position `i`, where `#φ(i)` counts the positions `j < i` satisfying `φ`: `w, i ⊨ a` iff
`a ∈ wᵢ`; negation and conjunction are Boolean; `F φ` holds iff `φ` holds at some `j` with
`i ≤ j ≤ n`, and `G φ` iff `φ` holds at every such `j`; `M φ` holds iff `i ≤ 2 #φ(i)`;
`H φ` holds iff `2 #φ(i) = i`; `MF a` holds iff `#b(i) ≤ #a(i)` for every letter `b`.
It also includes the identities `#φ(0) = 0`, that `M φ` and `H φ` hold at position `0`,
that `H φ` holds only at even positions, and that `H φ` holds iff both `M φ` and `M ¬φ`
hold.
