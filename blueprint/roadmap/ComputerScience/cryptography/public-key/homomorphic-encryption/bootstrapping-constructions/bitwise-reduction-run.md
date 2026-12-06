# Bitwise Reduction Run

Execute the black-box splice with the first-stage output cached. The second
component counts only transitions of `choose`, `guess` and `encrypt`. By convention,
sampling the coordinate and coins, splicing ciphertexts, coordinate bookkeeping,
subroutine input loading, output reading and dispatch are not separately charged.
For a nonempty word and a sampled coordinate, there are exactly `ℓ - 1` encryption
calls; for an empty word there are none.
