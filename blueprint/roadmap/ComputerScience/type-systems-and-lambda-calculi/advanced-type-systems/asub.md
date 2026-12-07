# Syntax-directed subtyping rules of kernel F-sub

The syntax-directed rules of kernel F-sub: every type is a
subtype of `top`; a variable is a subtype of itself and of every supertype of its bound; arrows
are contravariant in the domain and covariant in the codomain; sums are covariant; and two
quantifiers with the same bound `σ` are related when their bodies are, opened at every fresh
variable bound to `σ`. The `top` and variable rules require a well-formed context and
well-formed types, and the quantifier rule a well-formed bound.
