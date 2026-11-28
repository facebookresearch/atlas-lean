# Push Token

One step of the postfix reader: push a variable, or replace the top two subexpressions `a`,
`b` (in written order) by `c(a, b)`. `none` records a stack underflow or an unknown token kind.
