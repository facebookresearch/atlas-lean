# Rajan-Abbott-Sompolinsky stimulus-dependent suppression of chaos

A sufficiently strong periodic input suppresses chaos in random recurrent rate networks; the critical input amplitude separating chaotic and entrained regimes is non-monotone in frequency, with a minimum at an intermediate resonant frequency.

Let $\dot x_i = -x_i + g \sum_{j=1}^{N} J_{ij} \tanh(x_j) + I \cos(\omega t + \theta_i)$, $i = 1, \dots, N$, with i.i.d. Gaussian couplings $J_{ij} \sim N(0, 1/N)$, gain $g > 1$ (chaotic without input), amplitude $I \ge 0$, frequency $\omega > 0$ and i.i.d. uniform phases $\theta_i$, in the limit $N \to \infty$ described by dynamical mean-field theory.

**Theorem (Rajan, Abbott and Sompolinsky, 2010).** Under the hypotheses above, the mean-field equations have a periodic solution entrained to the input, and its stability is governed by the linear two-time equation for the autocorrelation $\Delta(t, s)$ of small perturbations,

$$
(1 + \partial_t)(1 + \partial_s)\, \Delta(t, s) = g^2\, q(t, s)\, \Delta(t, s), \qquad q(t, s) = \mathbb{E}\big[\operatorname{sech}^2\big(x(t)\big)\operatorname{sech}^2\big(x(s)\big)\big] ,
$$

with the expectation over the Gaussian mean-field process: the entrained state is the attractor when solutions of this equation decay, and the critical amplitude $I_c(g, \omega)$ is where their growth exponent vanishes. Computing this boundary numerically, together with network simulations, the authors find $I_c(g, \omega)$ non-monotone in $\omega$ with a minimum at an intermediate frequency of the order of the inverse network time constant.

## Depends on

None.

## Proof depends on

- [Sompolinsky–Crisanti–Sommers random recurrent rate network](../../neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/chaotic-rate-network-dmft/sompolinsky-crisanti-sommers-random-rate-network.md)
- [Dynamical mean-field effective Gaussian process of random rate networks](../../neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/chaotic-rate-network-dmft/scs-dynamical-mean-field-gaussian-process.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Driven random network and its dynamical mean-field equations.
2. Stability of the entrained periodic solution and the transition criterion.
3. Phase diagram I_c(g, omega) and its resonant minimum.

## Sources

- [K. Rajan, L. F. Abbott and H. Sompolinsky, *Stimulus-dependent suppression of chaos in recurrent neural networks*, Phys. Rev. E 82 (2010), 011903](https://doi.org/10.1103/PhysRevE.82.011903)
