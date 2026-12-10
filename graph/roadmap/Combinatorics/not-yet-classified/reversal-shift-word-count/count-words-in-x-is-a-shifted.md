# A108081 counts the words of `X`

For `n ≥ 1` the number of words of `XWord`
of length `n` is `a (n - 1)`. A comment on the [A108081](https://oeis.org/A108081)
entry writes this count as `a(n+1)` for `n ≤ 12` and asks whether it always holds; the
statement uses the index that the entry's offset `0` and its listed words give
(`1`, `2` and `7` words of lengths `1` to `3`, against `a 0`, `a 1`, `a 2`).

Statement copied verbatim from `FormalConjectures/OEIS/108081.lean`
(`OeisA108081.count_words_in_x_is_a_shifted`).
