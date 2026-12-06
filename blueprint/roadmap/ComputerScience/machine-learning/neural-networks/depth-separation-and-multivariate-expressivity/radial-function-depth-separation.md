# Eldan–Shamir radial depth separation between two and three layers

In high dimension $d$, there exists an approximately radial bounded function representable by a polynomial-width 3-layer network that every 2-layer network requires width $\Omega(e^{cd})$ to approximate to constant $L^2(\mu)$ error.

Let $\sigma : \mathbb{R} \to \mathbb{R}$ be a measurable activation satisfying the polynomial-growth and univariate universal-approximation assumptions of Eldan and Shamir (which include ReLU, sigmoid, and threshold activations), with activation-dependent constant $c_\sigma > 0$.

There exist universal constants $c, C > 0$ such that for every sufficiently large integer $d \ge 1$, there exist a Borel probability measure $\mu$ on $\mathbb{R}^d$ (with a radial density decaying polynomially in $\|x\|_2$) and an approximately radial function $g : \mathbb{R}^d \to [-2, 2]$ supported on $\{x \in \mathbb{R}^d : \|x\|_2 \le C \sqrt{d}\}$ satisfying:

1. **Three-layer representability.** $g$ is expressible exactly by a 3-layer feedforward network (two hidden layers) with activation $\sigma$ and width at most $C c_\sigma d^{19/4}$.
2. **Two-layer exponential lower bound.** Every 2-layer network (one hidden layer) $f(x) = \sum_{j=1}^m a_j \sigma(\langle w_j, x \rangle + b_j) + a_0$ with width $m \le c e^{c d}$ satisfies

    $$
    \int_{\mathbb{R}^d} \bigl(f(x) - g(x)\bigr)^2 \, d\mu(x) \ge c.
    $$

## Depends on

- [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md)
- [Two-layer ReLU network with bias](../../supervised-learning/two-layer-neural-networks-and-barron-space/two-layer-re-lubias.md)

## Proof depends on

- [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md)
- [Two-layer ReLU network with bias](../../supervised-learning/two-layer-neural-networks-and-barron-space/two-layer-re-lubias.md)
- [Depth separation for ReLU networks](../oscillation-lower-bound-for-iterated-tent-maps/depth-separation.md)

## Expansion

A complete expansion separates the Fourier-analytic lower bound from the 3-layer construction:

1. **Fourier support of ridge functions.** For a single hidden neuron $x \mapsto \sigma(\langle w, x\rangle + b)$ multiplied by the radial weight $\varphi$, show that its tempered distributional Fourier transform concentrates along the line $\mathbb{R} w$, so a width-$m$ two-layer network has Fourier mass concentrated on a union of $m$ lines (or thin tubes after smoothing).
2. **High-dimensional target.** Construct the approximately radial oscillating function $g$ supported in $\|x\|_2 \le C\sqrt{d}$ whose Fourier transform (via Hankel/Bessel transforms) has $\Omega(1)$ energy spread isotropically across a high-frequency spherical shell of radius $\Theta(\sqrt{d})$, where any $m$ tubes capture at most $O(m e^{-cd})$ mass.
3. **Three-layer construction.** Approximate $\|x\|_2^2 = \sum_{i=1}^d x_i^2$ in the first hidden layer with $O(c_\sigma d^{19/4})$ neurons and compose with a univariate radial profile in the second hidden layer to obtain $g$ exactly.

## Sources

- R. Eldan and O. Shamir, *The power of depth for feedforward neural networks*, Proceedings of the 29th Conference on Learning Theory (COLT 2016), PMLR 49, 907–940, Theorem 1. <https://proceedings.mlr.press/v49/eldan16.html>
