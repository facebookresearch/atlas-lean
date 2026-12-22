# Natural join of multisets of tuples (occurrence semantics)

For multisets `r` and `s`
of tuples, every pair of an occurrence of `t` in `r` and an occurrence of `u` in `s` with `t`
and `u` compatible contributes one occurrence of `merge t u`; nothing is deduplicated. This is
the multiplicity specification of the physical join operators on untyped tuples, not a type
of bag relations. Deciding compatibility needs `[Fintype A]` and `[DecidableEq D]`.
