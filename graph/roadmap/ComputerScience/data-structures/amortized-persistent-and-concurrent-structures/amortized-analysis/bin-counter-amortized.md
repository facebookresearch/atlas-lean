# Bin Counter Amortized

The rose-tree amortized binary counter. `empty` has arity `0` and
`incr` arity `1`; the invariant is `True`; the potential is the
number of `true` bits. Empty execution returns `[]` for every
argument list, increment on `[bs]` is `binCounterIncr bs`, and other
increment argument lists return `[]`. Empty cost is `1`, increment
on `[bs]` costs `binCounterTIncr bs`, and other increment argument
lists cost `0`; the bounds are `1` for empty and `2` for increment.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Examples.thy`, `Bin_Counter`.) The three fallback cases are ours; the AFP source
leaves them undefined.
