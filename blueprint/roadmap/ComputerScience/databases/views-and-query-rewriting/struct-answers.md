# Answers of a query in a structure

`structAnswers M Q` is the set of evaluated head
tuples `Q.head.map (Term.eval σ)` of the assignments `σ` with `StructSatisfies M Q σ`.
