# Emission

The observation factor of epoch `i` for a move from state `a` at boundary `i` to state `b` at
boundary `i + 1`, with the factors of `observationFactors` at frequency `frequency a`. A move to a
nonzero state from state `0`, or to a nonzero state in the last epoch, has factor `0`. A move to
state `0` has the merged-population factor when `a = 0` or the derived samples `D` form one block at
boundary `i`, and `0` otherwise. A move between nonzero states has the separate-class factor.
