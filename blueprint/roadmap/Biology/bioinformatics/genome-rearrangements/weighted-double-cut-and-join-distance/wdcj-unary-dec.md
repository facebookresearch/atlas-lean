# Wdcj Unary Dec

wDCJ-dist as a decision problem over bitstrings, its intergene sizes and bound in unary: a
bitstring is accepted exactly when it decodes, under the canonical bitstring encoding, to a unary
instance `u` whose numbers are in unary (`IsUnary`) and whose binary form `ofUnary u = (x, K)`
has a well-formed input `x` such that at most `K` wDCJs transform the first weighted genome of
`x` into the second. Every other bitstring is rejected.
