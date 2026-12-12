# Limit function of rescaled iterates of the mean map

With `b = 1 + v`,
`limitFunction v x = limUnder atTop (fun n ↦ (meanMap v)^[n] (x / b ^ n))`; where the sequence
does not converge, `limUnder` returns an unspecified value.

## Sources

- P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Eq. (5), https://doi.org/10.1007/s00285-017-1154-1.
