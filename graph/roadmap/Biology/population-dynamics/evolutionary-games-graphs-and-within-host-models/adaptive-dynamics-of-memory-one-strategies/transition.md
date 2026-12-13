# Outcome chain of two memory-n strategies

For vectors `p, q` indexed by the histories of
the last `n + 1` outcomes (oldest first; `0, 1, 2, 3` are `CC, CD, DC, DD`, own move first), the
matrix on histories has entry `x · y` at `(h, h')` when `h'` is `h` with its oldest outcome dropped
and a new outcome `o` appended (`Fin.init h' = Fin.tail h`), and `0` otherwise. Here `x` is `p h`
if the own move of `o` is `C` and `1 - p h` if it is `D`, and `y` is `q h̄` if the co-player's move
of `o` is `C` and `1 - q h̄` if it is `D`, where `h̄` is `h` with `CD` and `DC` exchanged in every
outcome (the co-player's view of `h`).

## Sources

- P. LaPorte, C. Hilbe and M. A. Nowak, PLoS Comput. Biol. 19 (2023), e1010987, Eq. (4) (memory one) and Methods, proof of Proposition 7 (memory `n`).
