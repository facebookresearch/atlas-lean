# PPTForward

Efficient randomized adaptive forward-query distinguishers, represented extensionally.
One pair of polynomial-time transcript functions works at every parameter and for every oracle.
Coins and rounds have polynomial bounds in `n`; query and answer strings have at most `b n` bits.
Short queries are padded with false bits. Overlong queries halt as in `evalOracle`.

For polynomially bounded `b`, the input and every history have polynomial length in `n`, so
polynomial time for each transcript function gives polynomial total local computation. This bounds
only the transcript functions' work: the evaluator uses the cap `b n` outside them, so the whole
evaluator runs uniformly in polynomial time only when `b` is polynomial-time computable in unary, or
when the cap is supplied as an input. Equality of outputs against every oracle suffices for the
existing PRP experiments. This requirement bounds local computation as well as queries; it provides
no inverse oracle.
