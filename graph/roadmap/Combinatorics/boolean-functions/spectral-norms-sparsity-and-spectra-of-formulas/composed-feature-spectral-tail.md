# A spectral-tail bound for a Boolean combination of noisy features

Let $m$ Boolean features on $n$ uniform sign bits feed an arbitrary Boolean gate, and let
$h$ be its output represented by signs. Multiply the input coordinatewise by an independent
mask drawn from a nonempty finite uniform seed. Suppose that on every frequency in a
specified family $F$ the mean mask parity is at most $a$. Then $(1-a)$ times the sum
of squared Fourier coefficients of $h$ on $F$ is at most twice the sum of the individual
features' flip probabilities. All features use the same perturbation; no independence
between their outputs or between mask coordinates is required.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Proposition 3.3, p. 70, relates concentration to independent bit noise; §5.5, p. 131, applies noise sensitivity to threshold compositions. The finite mask-moment bound for a Boolean combination of the supplied features is proved here.
