# Satisfaction of a query body in a structure

`StructSatisfies M Q σ` holds exactly when
`∀ a ∈ Q.body, a.2.map (Term.eval σ) ∈ M a.1`. Assignments range over all of `ℕ` and fix
constants, as in `Satisfies`.
