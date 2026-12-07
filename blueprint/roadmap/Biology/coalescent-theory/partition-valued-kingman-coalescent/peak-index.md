# Peak Index

`peakIndex L i` is the zero-based position of record $i+1$; position $p$ represents
label $p+2$. Start the first search at position $0$. After selecting position $p$, start
the next search at $p+1$. On each such suffix choose the least position attaining its
maximum (the first in a tie). If no position attains a maximum, return the starting
position of that search instead.

## Sources

- Linglong Yuan, *On a Markov chain related to the individual lengths in the recursive construction of Kingman's coalescent*, [arXiv:2310.14882v3](https://arxiv.org/abs/2310.14882v3), §3, the successive maxima in (3.2).
