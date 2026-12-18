# Eldan–Shamir radial depth separation between two and three layers

In high dimension $d$, there exists a bounded function computed by a polynomial-width 3-layer network, close in $L^2(\mu)$ to a compactly supported radial target, that every 2-layer network requires width $\Omega(e^{cd})$ to approximate to constant $L^2(\mu)$ error.

Let $\sigma : \mathbb{R} \to \mathbb{R}$ be a measurable activation satisfying the polynomial-growth and univariate universal-approximation assumptions of Eldan and Shamir (which include ReLU, sigmoid, and threshold activations), with activation-dependent constant $c_\sigma > 0$.

There exist universal constants $c, C > 0$ such that for every sufficiently large integer $d \ge 1$, there exist a Borel probability measure $\mu$ on $\mathbb{R}^d$ (with a radial density decaying polynomially in $\|x\|_2$) and a function $g : \mathbb{R}^d \to [-2, 2]$ satisfying:

1. **Three-layer representability.** $g$ is computed by a 3-layer feedforward network (two hidden layers) with activation $\sigma$ and width at most $C c_\sigma d^{19/4}$, and it approximates in $L^2(\mu)$ a radial target supported on $\{x \in \mathbb{R}^d : \|x\|_2 \le C \sqrt{d}\}$, as in the proof of Eldan and Shamir.
2. **Two-layer exponential lower bound.** Every 2-layer network (one hidden layer) $f(x) = \sum_{j=1}^m a_j \sigma(\langle w_j, x \rangle + b_j) + a_0$ with width $m \le c e^{c d}$ satisfies

    $$
    \int_{\mathbb{R}^d} \bigl(f(x) - g(x)\bigr)^2 \, d\mu(x) \ge c.
    $$

## Remarks

- Theorem 1 of Eldan and Shamir, as printed, says that $g$ takes values in $[-2, +2]$, vanishes outside $\{x : \|x\| \le C\sqrt{d}\}$, and is computed by a network with 3 layers and width $C c_\sigma d^{19/4}$. This page places the support on the radial target that the network approximates, as in their proof.

## Depends on

- [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md)
- [Two-layer ReLU network with bias](../../supervised-learning/two-layer-neural-networks-and-barron-space/two-layer-re-lubias.md)

## Proof depends on

- [Rectified linear unit](../iterated-tent-map-as-a-feedforward-relu-network/relu.md)
- [Two-layer ReLU network with bias](../../supervised-learning/two-layer-neural-networks-and-barron-space/two-layer-re-lubias.md)
- [Depth separation for ReLU networks](../oscillation-lower-bound-for-iterated-tent-maps/depth-separation.md)

## Expansion

A complete expansion separates the Fourier-analytic lower bound from the 3-layer construction:

1. **Fourier support of ridge functions.** Show that the (unweighted) tempered distributional Fourier transform of a single hidden neuron $x \mapsto \sigma(\langle w, x\rangle + b)$ is supported on the line $\mathbb{R} w$. Multiplying by $\varphi$, the square root of the density of $\mu$, convolves it with the Fourier transform of $\varphi$, a ball indicator, so $\varphi$ times a width-$m$ two-layer network has Fourier transform supported in a union of $m$ tubes.
2. **High-dimensional target (Eldan–Shamir, §2 proof sketch).** Construct the compactly supported radial target, supported in $\|x\|_2 \le C\sqrt{d}$, such that $\varphi$ times the target has $\Omega(1)$ of its Fourier mass outside a ball, spread so that any $m$ tubes capture at most $O(m e^{-cd})$ of it (via Hankel/Bessel transforms). Compare this weighted target with the tubes to get the $L^2(\mu)$ distance, then transfer the distance from the target to the approximating 3-layer network $g$.
3. **Three-layer construction.** Approximate $\|x\|_2^2 = \sum_{i=1}^d x_i^2$ in the first hidden layer with $O(c_\sigma d^{19/4})$ neurons and compose with a univariate radial profile in the second hidden layer to obtain $g$ approximating the radial target.

## Sources

- R. Eldan and O. Shamir, *The power of depth for feedforward neural networks*, Proceedings of the 29th Conference on Learning Theory (COLT 2016), PMLR 49, 907–940, Theorem 1. <https://proceedings.mlr.press/v49/eldan16.html>
