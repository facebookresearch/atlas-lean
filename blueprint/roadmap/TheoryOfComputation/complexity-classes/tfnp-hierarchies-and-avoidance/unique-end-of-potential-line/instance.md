# END-OF-METERED-LINE instances

An instance on `n`-bit strings (`Fin n → Fin 2`) consists
of a successor map `S`, a predecessor map `P` and a meter `V` with values `0, 1, …, 2 ^ n`, such
that `P 0 = 0`, `S 0 ≠ 0` and `V 0 = 1`, where `0` is the all-zero string. The maps are arbitrary
functions, so the evaluations of Boolean circuits are instances.

## Sources

- P. Hubáček and E. Yogev, ECCC TR16-063, Definition 4.1.
