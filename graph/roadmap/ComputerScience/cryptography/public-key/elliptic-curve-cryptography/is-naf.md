# Non-adjacent form

For an integer `a`, a list `ds` of integers, read least significant
digit first, is a non-adjacent form (NAF) of `a` if `a = ∑ i ∈ range ds.length, ds[i] * 2 ^ i`,
every digit lies in `{-1, 0, 1}`, and `ds[i] * ds[i + 1] = 0` whenever `i + 1 < ds.length`, so that
no two adjacent digits are nonzero. When the last digit is nonzero, the NAF has length
`ds.length`.

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Chapter 11 in the author's version 2.0: Definition 11.1.1, for `a ≥ 1`.
