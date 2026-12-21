# Mem answers

Membership in the answer set with constants: `t ∈ answers D Q` holds exactly when some
assignment `σ`, ranging over all of `ℕ` with constants fixed, satisfies the body of `Q` in `D`
and maps the evaluated head to `t`: `∃ σ, Satisfies D Q σ ∧ Q.head.map (Term.eval σ) = t`.
