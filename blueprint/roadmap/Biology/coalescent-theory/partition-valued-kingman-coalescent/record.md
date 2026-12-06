# Record

`record i ω` is $(R_{i+1},A_{i+1})$ for the lengths of the recursively attached edges:
$L_{n+2}$ is `(attachment ω n).2`. First search all labels starting at $2$, then search
strictly after the previous record label. At each step choose the least label attaining
the largest length on that suffix; if there is no maximum, use the suffix's first label
as a fallback. The second component is the chosen label. The first is one plus the number
of earlier labels with strictly longer lengths; for an attained maximum this is the rank
among all provisional lengths.

## Sources

- Linglong Yuan, *On a Markov chain related to the individual lengths in the recursive construction of Kingman's coalescent*, [arXiv:2310.14882v3](https://arxiv.org/abs/2310.14882v3), Definition 1 and (3.2).
