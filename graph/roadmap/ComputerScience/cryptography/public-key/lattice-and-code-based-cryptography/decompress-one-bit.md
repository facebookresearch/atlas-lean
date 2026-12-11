# One-bit decompression

For nonzero `q` at width one, decompression of `0` gives `0` and
of `1` gives the residue of `(q + 1) / 2` (natural division) modulo `q`. In particular, for odd
`q`, the second value rounds the half-integer `q/2` up, as in the CRYSTALS-Kyber 3.02
specification, §1.1, p. 5.
