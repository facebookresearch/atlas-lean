# Low Kernel

Critical low-population transition kernel: up and down each have probability `q = 1 - p`, and
holding has probability `1 - 2q`. A downward step from `0` stays at `0`, so from `0` the chain moves
up with probability `q` and stays with probability `1 - q`. These are the transitions of `L` at
`f = f_c` given by Ben-Ari, Matzavinos and Roitershtein (Electron. Commun. Probab. 16 (2011),
Section 1) for `1/2 < p < 1`; for other `p`, negative weights are replaced by `0`.
