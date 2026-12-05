# Dichotomous Game

Coarsened antibiotic-treatment game. Two physicians (`Fin 2`) each see one patient per
period; the E-state counts remaining antibiotic doses. The continuous diagnostic signal has
been coarsened to high/low at threshold `T`: `F T` is the probability of a low signal and
`pH` (`pL`) the induced posterior of a high (low) signal. Effectiveness per dose is `α`;
`r1` and `r2` are the utilities of a bacterial infection without and with effective
treatment. In the source `F`, `pH` and `pL` arise as the distribution function and the
conditional expectations `E[p | p ≥ T]` and `E[p | p < T]` of a strictly positive
continuous density on `[0,1]`; the wanted theorem below imposes the posterior bounds this
construction guarantees (`0 ≤ pL < T ≤ pH ≤ 1`) as hypotheses. The equilibrium condition
uses only these coarsened parameters.
