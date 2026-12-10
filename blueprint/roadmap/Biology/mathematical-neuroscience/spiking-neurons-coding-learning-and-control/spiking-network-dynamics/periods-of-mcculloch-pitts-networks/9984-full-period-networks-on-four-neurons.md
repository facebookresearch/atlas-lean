# 9984 full-period networks on four neurons

This page asks how many McCulloch–Pitts networks with no external input on four neurons reach the largest possible period. It counts them one by one and also up to relabelling neurons and flipping bits.

**Setting.** A McCulloch–Pitts network on $n$ neurons, with no external input, is a map $\Phi:\{0,1\}^n \to \{0,1\}^n$ whose coordinates are linear threshold functions

$$\Phi(x)_i = H\Big(\sum_{j=1}^n w_{ij}x_j - \theta_i\Big), \qquad H(d) = \begin{cases}1 & d \ge 0,\\ 0 & d < 0,\end{cases}$$

with real weights $w_{ij}$ and thresholds $\theta_i$, iterated synchronously. Its *period* is the length of its longest cycle. A network is *full-period* when its period is $2^n$, that is, when $\Phi$ is a single cyclic permutation of all $2^n$ states. Networks count as the same when they are the same map $\Phi$. Call two networks isomorphic if one becomes the other by permuting the neurons and flipping bits. Here permuting relabels the coordinates of every state, and flipping complements a fixed set of coordinates of every state; both are applied to the input and to the output of the map.

**Proposition.** Counting full-period networks on four neurons, by computer search: for $n = 4$ there are $9984$, in $56$ classes (isomorphism classes).

## Sources

- V. Chvátal and M. Goldsmith, "Can brains generate random numbers?", in *AIP Conference Proceedings*, AIP, 2013, 271–273, <https://doi.org/10.1063/1.4776527>. Preprint version: arXiv:1208.6451 (2012), Section 4 (the case $n = 4$), <https://doi.org/10.48550/arXiv.1208.6451>.
