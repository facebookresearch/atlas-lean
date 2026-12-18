# Lazy evaluation

The big-step evaluation relation `M ⇓ V` of the lazy λ-calculus. An
abstraction evaluates to itself, and an application `M N` evaluates to `V` when `M` evaluates to
an abstraction `λ. P` and the body `P` instantiated with the unevaluated argument `N` evaluates to
`V`.
