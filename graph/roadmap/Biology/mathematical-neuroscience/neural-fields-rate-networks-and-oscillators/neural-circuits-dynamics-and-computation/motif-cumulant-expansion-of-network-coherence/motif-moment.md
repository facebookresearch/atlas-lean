# Motif Moment

For an $N\times N$ matrix $W^0$, the motif moment is

$$\mu_{n,m}=N^{-(n+m+1)}\sum_{i,j}\big((W^0)^n(W^{0T})^m\big)_{ij}.$$

For a $0/1$ adjacency matrix with $W^0_{ij}=1$ for a connection from $j$ to $i$ (the source's convention), it is the frequency of $(n,m)$ motifs: pairs of directed walks of lengths $n$ and $m$ from a common source. For any other real matrix it is the same weighted count. For a nonempty network $\mu_{0,0}=1$.

## Sources

- Y. Hu, J. Trousdale, K. Josić and E. Shea-Brown, *Local paths to global coherence: cutting networks down to size*, arXiv:1212.4239; Section III, after Equation (5). <https://doi.org/10.48550/arXiv.1212.4239>
