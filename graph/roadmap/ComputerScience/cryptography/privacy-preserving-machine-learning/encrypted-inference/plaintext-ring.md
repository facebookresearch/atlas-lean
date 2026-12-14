# Plaintext Ring

HElib's plaintext ring in coefficient-first form: reduce coefficients modulo `p^r`,
then quotient by the `m`-th cyclotomic polynomial. HElib uses `m ≥ 2`, `p` prime coprime
to `m`, and `r ≥ 1`; the quotient itself makes sense for all three natural parameters.
