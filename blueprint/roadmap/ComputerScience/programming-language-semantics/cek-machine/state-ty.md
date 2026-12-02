# Typed machine states

A state that evaluates the erasure of a term of type `A`, in an
environment typed by the term's context, under a continuation from `A` to `R`, has type `R`; so
does a state that returns a closure of type `A` to a continuation from `A` to `R`.
