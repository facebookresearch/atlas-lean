# Totalization of a partial commutative monoid

Suppose `op` is a commutative
`Option`-valued operation on `M`, has a left unit `e`, and is associative with undefined
intermediate products propagated by `Option.bind`. There is a resource algebra on `Option M`
whose product on `some a` and `some b` is `op a b` and whose `none` is absorbing and the only
invalid element. Its unit is `some e`, and every core is `some e` embedded in `WithOne (Option M)`.
