# The state of the cubic algorithm

For every variable `x`, the tokens found so far, the
successors of `x` in the inclusion graph and, for every token `t`, the conditional inclusions
registered for `x` and `t` while the guard token was absent (retained after they fire); and a
worklist of pairs of a token and a variable (Møller and Schwartzbach, *Static Program
Analysis*, §9.2).
