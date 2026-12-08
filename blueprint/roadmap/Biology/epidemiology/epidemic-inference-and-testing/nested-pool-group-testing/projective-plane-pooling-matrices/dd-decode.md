# Definite-defectives (DD) decoder

For a binary pooling matrix `H : Matrix ι α Bool`
(`H i j = true` when sample `j` goes into pool `i`) and test outcomes `y : ι → Bool`
(`y i = true` when pool `i` tests positive), the verdict on sample `j` is

* `negative` if `j` lies in a pool `i` with `y i = false` (step (i));
* otherwise `positive` if `j` lies in a pool `i` with `y i = true` all of whose other samples are
  declared negative by step (i), so that `j` is the only sample of that positive pool not yet
  declared negative (step (ii));
* otherwise `undecoded`.

## Sources

- Y.-J. Lin, C.-H. Yu, T.-H. Liu and C.-S. Chang, *Constructions and comparisons of pooling matrices for pooled testing of COVID-19*, arXiv:2010.00060, version 2 (2021), Section II-B: the DD algorithm.
