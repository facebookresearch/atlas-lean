# One-step β-reduction of named terms

Assume that every finite set of names misses some
name. `NamedBeta m n` holds when `n` is obtained from `m` by contracting one β-redex
`(λx. m₀) n₀` to `m₀[x := n₀]`, with CSLib's capture-avoiding substitution, anywhere in `m`, up
to α-equivalence of both sides: it is the compatible closure of the β-rule, closed under
α-equivalence.
