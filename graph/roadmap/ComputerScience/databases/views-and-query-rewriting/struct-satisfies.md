# Satisfaction of a query body in a structure

For a structure `M`, a conjunctive query `Q`
and an assignment `σ : ℕ → ℕ`, `StructSatisfies M Q σ` means that each body atom's evaluated
argument tuple belongs to the relation named by that atom. Evaluation fixes constants.
