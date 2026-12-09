# Length enumerate and product count

For `n > 0`, the output list has length less than `4*n`, and its length times `n`
times `⌈log₂ n⌉ + 1` is no greater than `4*n*n*(n+1)`. This is a bound on the number
of terms in the dot products for all output bits, not a machine runtime.
