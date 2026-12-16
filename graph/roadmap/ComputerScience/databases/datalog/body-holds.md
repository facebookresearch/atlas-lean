# Body Holds

The body of a conjunctive query with constants `Q` holds in a set of facts `K` under an
assignment `σ` when every body atom `(r, ts)`, with its terms evaluated by `σ` (constants
fixed), gives a fact `(r, ts.map (Term.eval σ))` of `K`. Assignments range over all of `ℕ`.
