# Full-period McCulloch–Pitts networks exist

This page asks whether, for each number of neurons, some McCulloch–Pitts network with no external input runs through every one of its states before repeating. That property is a prerequisite for a network that behaves irregularly, the way a pre-seizure brain state does.

**Setting.** The Heaviside function is $H(d) = 1$ for $d \ge 0$ and $H(d) = 0$ for $d < 0$. A McCulloch–Pitts network on $n$ neurons, with no external input, is a map $\Phi:\{0,1\}^n \to \{0,1\}^n$ whose coordinates are linear threshold functions

$$\Phi(x)_i = H\Big(\sum_{j=1}^n w_{ij}x_j - \theta_i\Big),$$

with real weights $w_{ij}$ and thresholds $\theta_i$, iterated synchronously. Its *period* is the length of its longest cycle. The period equals $2^n$ exactly when $\Phi$ is a single cyclic permutation of all $2^n$ states, so every trajectory visits every state.

**Proposition.** For every $n \ge 1$ there is an $n$-neuron McCulloch–Pitts network with period $2^n$.

## Proof sketch

The map $\Phi_n$ has period $2^n$ ([The McCulloch–Pitts map $\Phi_n$ has full period](the-mcculloch-pitts-map-phi-n-has-full-period.md)), and its coordinates are linear threshold functions ([The map $\Phi_n$ is a tuple of threshold functions](the-map-phi-n-is-a-tuple-of-threshold-functions.md)). So $\Phi_n$ is such a network.

## Sources

- V. Chvátal and M. Goldsmith, "Can brains generate random numbers?", in *AIP Conference Proceedings*, AIP, 2013, 271–273, <https://doi.org/10.1063/1.4776527>. Preprint version: arXiv:1208.6451 (2012), Section 2 (the answer is affirmative for every positive integer $n$) and the abstract, <https://doi.org/10.48550/arXiv.1208.6451>.
