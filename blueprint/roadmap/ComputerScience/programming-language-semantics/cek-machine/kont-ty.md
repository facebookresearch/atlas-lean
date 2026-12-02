# Typed continuations

`KontTy k A R` says that the continuation `k` takes a value of type
`A` to a final result of type `R`. The empty continuation returns its value. The frame that
evaluates the erasure of an argument `a` of type `A`, typed in an environment, takes a function
of type `A ⇒ B`. The frame that applies a function closure of type `A ⇒ B` takes an argument of
type `A`.
