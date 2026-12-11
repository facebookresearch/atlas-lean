# Moran Down

Downward transition probability `p(i,i-1) = (i(2n-i)(1-v) + u·i^2)/(2n)^2` of Ewens' two-allele
Moran chain on `{0, …, 2n}`, counting copies of one allele, with mutation probabilities `u` (away
from it) and `v` (toward it), for `0 ≤ u, v ≤ 1` (Ewens, as in Fulman (2024)). At `i = 0` the
formula gives `0`, as there is no state below `0`.
