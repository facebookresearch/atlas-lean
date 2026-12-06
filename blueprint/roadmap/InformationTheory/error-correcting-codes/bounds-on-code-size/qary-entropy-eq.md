# Unfolding of Mathlib's q-ary entropy function

For every natural number `q` and real number `p`, the value
`Real.qaryEntropy q p` is `p` times the logarithm of `q - 1`,
minus `p` times the logarithm of `p`, minus `1 - p` times the
logarithm of `1 - p`, with `q` cast to the reals in the first
logarithm as in the statement.
This theorem is the only use of the file's implementation import
`import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy`.
