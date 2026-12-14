# Packed Ops

Gates for a packed square product in `d*d` slots. `rotate a` reads `a` slots ahead,
`mask` is multiplication by a public zero–one vector, `sum` aggregates a finite family,
and `mul` multiplies slots. The correctness theorem states the required decoding laws;
this interface by itself makes no assumption about a cryptosystem.
