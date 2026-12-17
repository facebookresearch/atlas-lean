# Plaintext single substitution iff good

For a nonsingleton HElib dimension of the specified quotient order `D`, rotation by one
is a single polynomial substitution if and only if the generator already has order `D`
before quotienting. The coefficient characteristic need not be prime: `p` coprime to `m`
makes `m` a unit modulo `p^r`. This assumes nontrivial slots, a column, and compatible
`HypercubeCoordinates` for the Galois action: slot `q` is read after substitution by `u^(-q)`.
For finite columns the CRT constructor derives this from surjective translated readouts
with pairwise comaximal kernels and zero intersection, not from the quotient order alone.
