# The signed expansion `((3a) - (a)) / 2` is a non-adjacent form

For a natural number `a`,
subtract the binary digits of `a`, read as `0` beyond its most significant digit, from the
binary digits of `3 * a` position by position, without carries, and drop the least significant
digit of the result. The list `threeMulSubDigits a` so obtained, least significant digit first,
is a non-adjacent form of `a`, and it is the list `naf a` of the digits that the right-to-left
algorithm emits for `a` (`isNAF_naf`).

## Sources

- S. D. Galbraith, *Mathematics of Public Key Cryptography*, Chapter 11 in the author's version 2.0: Lemma 11.1.4 and the paragraph before it (a non-adjacent form of `a`, for `a ≥ 1`); the equality with the output of the right-to-left algorithm follows from the uniqueness of the non-adjacent form (Lemma 11.1.8).
