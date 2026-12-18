# Acceptance by Hahn's transformer

With the attention mode `mode`, the transformer accepts
a word $w$ if its readout of the last-layer activation at the end-of-sequence position of
$w\$$ is `true`.

## Sources

- M. Hahn, "Theoretical limitations of self-attention in neural sequence models", TACL 8 (2020), §3, "Formalizing Language Recognition" (the label is computed from the last activation $y^{(L)}_n$, obtained after reading the end-of-sequence symbol), read in arXiv:1906.06755v2.
