# Diffusively coupled oscillator field

For $N$ identical $m$-dimensional oscillators with
internal dynamics $f$ and coupling (output) function $H$, coupled through the weighted graph
Laplacian $L$ of `EndpointMapMultigraph.laplacian` with strength $\sigma$, the $i$-th component
is $F(X)_i = f(X_i) - \sigma \sum_j L_{ij}\, H(X_j)$
(L. M. Pecora and T. L. Carroll, Equation (1)).
