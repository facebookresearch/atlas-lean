# Ground

The ground instance of a rule `R` under an assignment `σ`, as a ground definite clause over
facts: its head is the head fact `(R.rel, R.query.head.map (Term.eval σ))` and its body lists
the facts `(a.1, a.2.map (Term.eval σ))` of the body atoms `a` of `R`.
