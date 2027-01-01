# Local homomorphisms factor through the local exponential

Let `e` be a local exponential map of `F` on `B(0, r)`, such as the one produced by
`LocalGroupLaw.exists_localExp_of_differentiableOn_of_comm_of_assoc`: holomorphic, with
`e 0 = 0`, derivative the identity at `0`, and `e (v + w) = F (e v) (e w)`. Let `h` be a map
on `B(0, s)` with `h 0 = 0`, `h (v + w) = F (h v) (h w)` and derivative `A` at `0`. Then near `0`
the map `h` factors as `e ∘ A`. Only differentiability of `h` at `0` is needed, and `e` need not
be injective on `B(0, r)`: the inverse function theorem makes it injective near `0`. The source
statement, which also assumes `e` injective on `B(0, r)`, is the special case.
