# Amortized Transfer

Data transferring an amortized structure `Base` on `S` to a state
type `T`, with `Op`, `S`, and `T` in independent universes. It consists
of `exec'`, `inv'`, natural-number `cost'`, real-valued `U'`, and
`hom : T → S`. Whenever every argument satisfies `inv'` and the
argument list has length `Base.arity f`, the proof fields say that
`hom` commutes with execution, `exec'` preserves `inv'`, and the
cost and bound equal those of `Base` on the mapped arguments; they
also say that `hom` maps `inv'` states to `Base.inv` states.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework.thy`, locale `Amortized2`.)
