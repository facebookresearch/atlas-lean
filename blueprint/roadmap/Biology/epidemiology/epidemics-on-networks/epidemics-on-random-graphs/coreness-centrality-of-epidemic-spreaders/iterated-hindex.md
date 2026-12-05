# n-order H-index of a graph vertex

For a simple graph $G$ on a finite vertex type, the
$n$-order H-index $h^{(n)}_i$ of a vertex $i$ is given by $h^{(0)}_i = k_i$, the degree of $i$,
and $h^{(n+1)}_i = \mathcal H(h^{(n)}_j : j \in N(i))$, the H-operator `Finset.hIndex` applied to
the $n$-order H-indices of the neighbours of $i$. The first-order index $h^{(1)}_i$ is the H-index
of $i$.

## Sources

- L. Lü, T. Zhou, Q.-M. Zhang and H. E. Stanley, Nature Communications 7 (2016) 10168, equation (2).
