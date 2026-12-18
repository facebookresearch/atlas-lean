# Wf

Well-formedness of a history for `A`, defined by
`wf A (.T f ts) ↔ ts.length = A.arity f ∧ ∀ t ∈ ts, wf A t`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`.)
