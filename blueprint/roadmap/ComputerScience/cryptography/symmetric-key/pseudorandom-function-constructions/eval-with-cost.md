# Eval With Cost

Evaluate the Naor–Reingold fold while counting modular multiplications and calls to
`PublicKey.gpow`. The result is `(output, multiplications, exponentiations)`. Each selected
key entry costs one multiplication; indexing, branching and counter updates are not charged.
The final group exponentiation is one operation in this arithmetic cost model.
