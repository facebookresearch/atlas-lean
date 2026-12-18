# Transfer

The transfer function of a node `v`, applied to a set `s` of program expressions: the empty set
at the entry; for an assignment `X = E`, the union of `s` and the nontrivial subexpressions of `E`,
without the expressions containing `X`; for a branch condition or output statement `E`, the union of
`s` and the nontrivial subexpressions of `E`; and `s` itself for `skip`.
