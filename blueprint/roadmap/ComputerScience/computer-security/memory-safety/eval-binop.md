# Binary operator evaluation

Integer arithmetic on integers; `add` and
`sub` also shift a pointer offset by an integer on the right; `eq` is total and
compares values structurally (so `nil = 0` is false and pointer equality
compares block and offset); `le` compares integers; `and`/`or` combine
booleans. Every other operand combination gives `nil`.
