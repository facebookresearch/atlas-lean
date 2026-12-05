# Lower

Lowering a type out of a binder: `Ty.lower c T` removes index `c` and decrements
every index above it. Meaningful when `c` is not free; for the `Let` conclusion
`Ty.lower 0 U`, the side condition `0 ∉ Ty.fv U` makes the removal vacuous.
