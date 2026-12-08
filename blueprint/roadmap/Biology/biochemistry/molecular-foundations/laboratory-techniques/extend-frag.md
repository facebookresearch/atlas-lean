# Extend Frag

One polymerase step: append the complement of the next template base with
the given sugar kind, unless the chain already ended with a dideoxynucleotide,
in which case extension is impossible (`none`). Termination is permanent: once
a dideoxynucleotide is added, `Extendable` becomes false for good.
