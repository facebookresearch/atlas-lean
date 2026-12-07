# Butterfly

Harvey's lazy Cooley–Tukey step with supplied precomputed quotient word `W'`. It first
subtracts `2p` from `X` if needed, then takes the high word of `W' * Y` and subtracts the two low
product words modulo `β`. The outputs add the lazy residue to the adjusted input or subtract it
from that input plus `2p`.
