# Mem answers

Membership in the answer set of a constant-free query: `t ∈ answers D Q` holds exactly
when some assignment `σ`, ranging over all of `ℕ`, satisfies the body of `Q` in `D` and maps
the head to `t`, i.e. `∃ σ : Assign, Satisfies D Q σ ∧ Q.head.map σ = t`.
