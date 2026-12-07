# Bitwise Reduction Run

The black-box splice for challenge bit `b`, key `pk`, coins `r`, coordinate `j`, encryption
coins `rs` and challenge ciphertext `c`. Let `x` be the word of `choose`'s output on `(pk, r)`
selected by `b`. Position `i` of the ciphertext word is `c` when `i = j`, and otherwise `encrypt`'s
output on `(pk, hybridWord x j i, rs i)`. The first component is `guess`'s output on
`(pk, ciphertexts, r)`; the second is the halting time of `choose` on `(pk, r)`, plus that of
`guess` on its input, plus that of `encrypt` at every position other than `j`. No other step is
charged.
