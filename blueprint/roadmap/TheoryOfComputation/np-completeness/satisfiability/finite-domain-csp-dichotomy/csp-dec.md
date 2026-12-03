# The constraint satisfaction problem CSP(A)

For a fixed finite template `A`, this is the
decision problem accepting a bitstring `x` exactly when `x` decodes, under the canonical
bitstring encoding, to a well-formed finite structure `X` over the signature of `A` with
nonempty domain and with `X → A`. Bitstrings that do not decode, decode to malformed
structures (including empty-domain triples, which are not `τ`-structures), or use another
signature are rejected.
