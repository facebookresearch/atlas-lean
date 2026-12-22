# Completeness from valid schematic primitive tiles

Suppose every member of the finite
catalog is valid for the supplied IR and instruction semantics, and every ranked operator is
accepted by a catalog pattern with a hole at each immediate operand. The same entry can accept
arbitrarily many operators of its arity. Then every well-sorted tree has an unrestricted tiling
from any starting address `addr`: the result is `some addr` for an expression and `none` for a
statement.
