# Congruence-closure algorithm by union-find

Start from `unionEquations E`, the
singleton classes on `subtermClosure E` (the set of subterms of the equations `E`) merged
along each equation of `E`, then run `ufSize E * ufSize E + 1` congruence sweeps
(`congrClosureAux`).
