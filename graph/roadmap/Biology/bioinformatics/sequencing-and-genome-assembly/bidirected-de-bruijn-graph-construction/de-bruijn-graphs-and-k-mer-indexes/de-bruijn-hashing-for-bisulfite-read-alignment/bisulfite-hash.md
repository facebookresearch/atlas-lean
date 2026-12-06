# Bisulfite Hash

XOR the first `ceil(m/w)-1` blocks and the final block aligned to the pattern's end.
For positive `m,w`, the number of initial blocks is `(m-1)/w`.
