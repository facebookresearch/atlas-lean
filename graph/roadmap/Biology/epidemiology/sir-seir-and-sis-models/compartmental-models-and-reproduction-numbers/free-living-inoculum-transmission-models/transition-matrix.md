# Transition Matrix

Transfers in order `(E, I_A, I_S, D, F)`: diagonal `1/τE, 1/τA, 1/τS, 1/τD, 1/τF`; off-diagonal
entries `-1/τE` at `(I_A, E)`, `-1/τA` at `(I_S, I_A)`, `-βA mA` at `(D, I_A)`, `-βS mS` at
`(D, I_S)` and `-1/τD` at `(F, D)`, all others zero. Only host exposures are new infections;
shedding belongs to this transfer matrix.
