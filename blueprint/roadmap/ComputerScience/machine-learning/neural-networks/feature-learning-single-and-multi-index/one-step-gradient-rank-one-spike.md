# Rank-one spike in the first-layer one-step gradient update

In the proportional regime $n/d \to \psi_1$ and $N/d \to \psi_2$, the first-layer one-step gradient matrix $G_0 = \frac{1}{\eta \sqrt{N}}(W_1 - W_0)$ concentrates in operator norm around the explicit empirical rank-one matrix $A = \frac{\mu_1}{n \sqrt{N}} X^\top y a_0^\top$ up to relative error $O(n^{-1/2} \log^2 n)$.

In the two-layer one-step gradient feature-learning model of Ba et al. ($W_0 \in \mathbb{R}^{d \times N}$ with i.i.d. $\mathcal{N}(0, 1/d)$ entries, $a_0 \in \mathbb{R}^N$ with i.i.d. $\mathcal{N}(0, 1/N)$ entries, $x_i \sim \mathcal{N}(0, I_d)$) under Assumption 1, let $\mu_1 = \mathbb{E}[\sigma'(Z)]$ for $Z \sim \mathcal{N}(0, 1)$ and define the empirical rank-one matrix

$$
A = \frac{\mu_1}{n \sqrt{N}} \, X^\top y a_0^\top \in \mathbb{R}^{d \times N}.
$$

Then (Ba–Erdogdu–Suzuki–Wang–Wu–Yang Proposition 2) there exist constants $c, C > 0$ such that for all sufficiently large $n, N, d$ in the proportional regime, with probability at least $1 - n e^{-c \log^2 n}$,

$$
\|G_0 - A\|_{\mathrm{op}} \le \frac{C \log^2 n}{\sqrt{n}} \, \|G_0\|_{\mathrm{op}}.
$$

At learning rate $\eta = \Theta(1)$, Ba et al. Theorem 3 characterizes the resulting BBP-type outlier singular value and alignment of the leading singular vector of $W_1 = W_0 + \eta \sqrt{N} G_0$ with the target direction $\theta^*$.

## Depends on

- [Two-layer neural network with one-step gradient feature learning](two-layer-one-step-gradient-feature-model.md)
- [Gaussian Hermite inner-product identity](hermite-gaussian-inner-product-identity.md)

## Proof depends on

- [Two-layer neural network with one-step gradient feature learning](two-layer-one-step-gradient-feature-model.md)
- [Gaussian Hermite inner-product identity](hermite-gaussian-inner-product-identity.md)

## Sources

- J. Ba, M. A. Erdogdu, T. Suzuki, Z. Wang, D. Wu, and G. Yang, *High-dimensional asymptotics of feature learning: how one gradient step improves the representation*, Advances in Neural Information Processing Systems 35 (NeurIPS 2022), 37932–37946, Proposition 2 and Theorem 3. <https://doi.org/10.52202/068431-2749>
