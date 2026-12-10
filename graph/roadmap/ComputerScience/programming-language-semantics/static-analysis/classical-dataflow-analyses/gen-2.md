# Gen

The expressions a node generates: none at the entry; for an assignment `X = E`, the nontrivial
subexpressions of `E` that do not contain `X`; for a branch condition or output statement `E`, the
nontrivial subexpressions of `E`; none for `skip`.
