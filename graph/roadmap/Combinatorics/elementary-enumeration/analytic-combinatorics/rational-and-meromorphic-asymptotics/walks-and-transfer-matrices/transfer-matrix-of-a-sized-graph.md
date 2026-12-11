# Transfer matrices of sized graphs

A sized graph is a finite directed multigraph with a size $\sigma(e)\in\mathbb Z_{>0}$ assigned to every edge. Use positive real edge weights $w(e)$. For the walk $(e_1,\ldots,e_k)$ take length $k$, size $\sum_{t=1}^{k}\sigma(e_t)$, and weight $\prod_{t=1}^{k}w(e_t)$.

The transfer matrix of this graph has entries $T_{ij}(z)=\sum_{e:i\to j}w(e)z^{\sigma(e)}$. In general a transfer matrix is a square matrix of polynomials with nonnegative coefficients. It is proper when $T(0)$ is nilpotent; the sized graph gives $T(0)=0$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, [§V.6.1, Definitions V.7–V.8 and (108), printed p. 357](https://ac.cs.princeton.edu/home/AC.pdf).
