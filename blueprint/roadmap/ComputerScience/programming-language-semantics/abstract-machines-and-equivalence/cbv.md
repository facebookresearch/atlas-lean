# Call-by-value reduction

One left-to-right call-by-value step on locally nameless terms.
A β-redex `(λ. M) N` fires only when the abstraction `λ. M` is locally closed and the argument
`N` is a value. Otherwise a step of the function of an application lifts to the application when
the argument is locally closed, and a step of the argument lifts once the function is a value.
Nothing reduces under an abstraction.
