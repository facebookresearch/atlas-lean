# Erasure of a typed term to the CEK machine

The erasure of an intrinsically typed term is
its raw erasure `Tm.erase` with the binder annotations forgotten: the variable at position `i` of
the context becomes the index `i`.
