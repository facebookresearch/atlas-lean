# Coal Set

Coalescence vectors of `k`-epoch histories; adjacent epochs may have equal sizes.
The model assumes `k ≥ 1`. Outside that domain, a zero-piece history has zero size function,
and Lean's totalized survival integral gives the zero vector in `coalSet n 0`.
