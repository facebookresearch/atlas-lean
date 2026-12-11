# Atick–Redlich optimal retinal whitening and denoising filter

Maximizing mutual information of a diagonal linear Gaussian sensory channel under a total output variance constraint yields an exact water-filling gain spectrum that decorrelates natural stimuli at high signal-to-noise ratio and suppresses modes below the activation threshold.

**Theorem.** In the common eigenbasis (spatial frequency modes $k = 1, \dots, d$) of a linear Gaussian sensory channel with signal power $S_k > 0$, input noise $N_k > 0$, isotropic output noise $\sigma_0^2 > 0$, and squared filter gains $G_k = |K_k|^2 \ge 0$, maximize the mutual information

$$
I(G) = \frac{1}{2}\sum_{k=1}^d \ln\!\left(1 + \frac{G_k S_k}{G_k N_k + \sigma_0^2}\right)
$$

subject to the output signal-plus-input-noise power budget $\sum_{k=1}^d G_k(S_k + N_k) \le P$ ($P > 0$) (equivalently, by Lagrangian duality, minimizing output power at fixed mutual information). Then $I(G)$ is strictly concave on $[0, \infty)^d$, and the unique optimal gain spectrum $G^*$ satisfies the Karush–Kuhn–Tucker condition for a unique Lagrange multiplier $\lambda > 0$:

$$
G_k^* = \max\!\left(0,\; \frac{\sigma_0^2}{2 N_k(S_k + N_k)}\left[\sqrt{S_k^2 + \frac{2 S_k N_k}{\lambda \sigma_0^2}} - (S_k + 2 N_k)\right]\right).
$$

In particular:

1. Mode $k$ is active ($G_k^* > 0$) if and only if its signal-to-noise threshold satisfies $S_k / [2\lambda \sigma_0^2 (S_k + N_k)] > 1$ (high input noise suppresses weak modes).
2. In the noiseless-input limit $N_k \to 0^+$, every mode shares the dimensionless activation threshold $2\lambda \sigma_0^2 < 1$; when this holds, every mode is active with exact gain $G_k^* = ((2\lambda)^{-1} - \sigma_0^2) / S_k$ and constant (exactly whitened) output signal power $G_k^* S_k = (2\lambda)^{-1} - \sigma_0^2$.

**Derivation.** Differentiating the $k$-th term of $I(G)$ gives

$$
\frac{\partial I}{\partial G_k} = \frac{\sigma_0^2 S_k}{2(G_k(S_k + N_k) + \sigma_0^2)(G_k N_k + \sigma_0^2)},
$$

which is strictly positive and strictly decreasing in $G_k \ge 0$ (hence strictly concave). Setting $\partial I / \partial G_k = \lambda(S_k + N_k)$ yields a quadratic in $G_k$. On an active mode the positive root gives the gain; otherwise the KKT inequality gives zero. As $N_k \to 0^+$, the derivative simplifies to $\frac{S_k}{2(G_k S_k + \sigma_0^2)} = \lambda S_k$, giving classical water-filling and high-SNR whitening.

## Depends on

- [Mutual information of a linear Gaussian sensory channel with input and output noise](gaussian-linear-channel-mutual-information.md)

## Proof depends on

- [Mutual information of a linear Gaussian sensory channel with input and output noise](gaussian-linear-channel-mutual-information.md)

## Sources

- J. J. Atick and A. N. Redlich, "Towards a theory of early visual processing," *Neural Computation* 2(3) (1990), 308–320, §2, Eqs. (2.1)–(2.4). <https://doi.org/10.1162/neco.1990.2.3.308>
- J. J. Atick and A. N. Redlich, "What does the retina know about natural scenes?," *Neural Computation* 4(2) (1992), 196–210. <https://doi.org/10.1162/neco.1992.4.2.196>
