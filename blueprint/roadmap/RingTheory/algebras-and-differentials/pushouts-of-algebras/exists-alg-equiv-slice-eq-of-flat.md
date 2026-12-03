# Pushouts of algebras

Flat base change preserves triple gluing of algebra automorphisms.

Given a pushout square with `M` flat over `B`, maps `B → B₁` and `B' → B₁`, three `B`-algebra
maps `p i : B' → B` over `B₁` that identify `B'` with the triples in `B³` whose
images in `B₁` agree (the `p i` are jointly injective, and every such triple
is their value at some element of `B'`), and three `B`-algebra maps `e i : N → M` that restrict
to the identity on `M` and send each `x ∈ B'` to `p i x`, every triple of `B`-algebra
automorphisms `t i` of `M` that is trivial modulo the extension to `M` of the kernel of
`B → B₁` glues to a `B'`-algebra automorphism `σ` of `N` with `e i (σ n) = t i (e i n)` for
every `i` and `n`. The glued automorphism is itself trivial modulo the extension to `N` of the
kernel of `B' → B₁`, and every `B'`-algebra map `σ' : N → N` with `e i (σ' n) = t i (e i n)` for
every `i` and `n` equals `σ`.
