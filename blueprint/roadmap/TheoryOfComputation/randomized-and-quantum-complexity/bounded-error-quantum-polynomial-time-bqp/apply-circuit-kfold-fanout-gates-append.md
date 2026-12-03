# Product structure before the counter

On a product witness, fan-out and the copies give
the state whose amplitude factors into the input-and-clean-counter state on the bits outside the
copies and, for each copy, the verifier's output state on that copy's bits.
This holds for well-formed gates: every gate of `gs` is well-formed on `x.length + m + a` wires
(`hgs`), since an out-of-range gate can break the factorization.
