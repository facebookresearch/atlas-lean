# Is Model

A set of facts `K` is a model of a program `P` when it satisfies every rule of `P`: for each
rule `R` of `P` and each assignment `σ` under which the body of `R` holds in `K`, the head fact
`(R.rel, R.query.head.map (Term.eval σ))` is in `K`.
