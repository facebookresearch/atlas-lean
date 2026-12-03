# Well-sorted intermediate-code tree

Relative to the Boolean operator classification
`returnsValue`, `WellSorted returnsValue t value` holds when the root of `t` has classification
`value` and every operand subtree is itself well sorted with classification `true`. Thus an
expression has only expression operands, and a statement may occur only at the root. Nullary
operators have no operand constraints.
