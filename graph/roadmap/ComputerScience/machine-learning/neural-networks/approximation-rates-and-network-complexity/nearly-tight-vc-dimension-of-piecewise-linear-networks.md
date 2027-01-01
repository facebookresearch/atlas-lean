# Nearly tight VC-dimension bounds for piecewise-linear networks

The VC dimension of a piecewise-linear network with $W$ weights and $L$ layers is $O(W L \log W)$, and this is tight up to a logarithmic factor.

**Theorem (nearly tight VC dimension of piecewise-linear networks).** For a feedforward network architecture with $W$ real parameters arranged in $L$ layers, whose computation units use a fixed piecewise-linear activation with finitely many pieces and whose output is thresholded by $\operatorname{sign}$, let $\operatorname{VCdim}$ denote the VC dimension of the class of $\{\pm 1\}$-valued functions it computes as the parameters range over $\mathbb{R}^W$. Then

$$
\operatorname{VCdim} = O(W L \log W).
$$

Moreover there is a universal constant $C$ such that for all $W, L$ with $W > C L > C^2$ there is a ReLU architecture with at most $W$ parameters and at most $L$ layers whose VC dimension is at least $c \, W L \log(W/L)$ for a universal $c > 0$. The same bounds hold for the pseudodimension.

## Expansion

The upper bound fixes the input points and counts the sign patterns of the network outputs as the parameters vary, layer by layer: on each region of parameter space where all activation patterns are fixed, the outputs are polynomials of degree at most the layer index, so Warren's bound on the number of sign patterns of polynomials applies. The lower bound uses bit-extraction networks that read many bits from few weights. Pages needed: Warren's sign-pattern theorem, the region-counting recursion over layers, and the bit-extraction construction.

## Depends on

- [VC dimension of sign-activation neural networks](../../supervised-learning/vc-dimension-of-sign-activation-neural-networks.md)

## Proof depends on

- [VC dimension of sign-activation neural networks](../../supervised-learning/vc-dimension-of-sign-activation-neural-networks.md)

## Sources

- P. L. Bartlett, N. Harvey, C. Liaw and A. Mehrabian, *Nearly-tight VC-dimension and pseudodimension bounds for piecewise linear neural networks*, Journal of Machine Learning Research 20(63), 1-17, 2019, Theorems 7 (upper bound) and 3 (lower bound). [jmlr.org](https://jmlr.org/papers/v20/17-612.html)
