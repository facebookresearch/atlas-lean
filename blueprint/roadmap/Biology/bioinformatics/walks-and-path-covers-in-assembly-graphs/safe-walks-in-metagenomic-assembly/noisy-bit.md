# Noisy observation of a bit

For `q ∈ [0, 1]` and `b : Bool`, the law on `Bool` with
mass `1 - q` at `b` and `q` at `!b`, that is `noisyBit q b c = flipMass q (xor c b)`.

## Sources

- Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016; arXiv:1602.03828, Section 2.1, equation (2).
