# Depression-dominance stability condition and bimodal competition under additive STDP

For a linear Poisson neuron under unclipped additive STDP with a positive non-Hebbian presynaptic drift, a negative STDP window integral stabilizes total synaptic weight and postsynaptic rate while positive causal overlap destabilizes all zero-sum difference modes.

**Theorem.** Consider a linear Poisson postsynaptic neuron with instantaneous firing intensity

$$
\lambda_{\mathrm{post}}(t) = \nu_0 + \sum_{j=1}^N w_j \int_0^\infty \epsilon(s)\, S_j(t - s)\, ds,
$$

where $\nu_0 \ge 0$, $\epsilon \ge 0$ is a bounded causal EPSP kernel with $\int_0^\infty \epsilon(s)\, ds = 1$, and $S_1, \dots, S_N$ are independent stationary Poisson spike trains of common rate $\nu > 0$. The couplings are excitatory, $w_j \ge 0$ for every $j$, so that $\lambda_{\mathrm{post}}$ is a valid intensity. Define the causal overlap $k_0 = \int_0^\infty W(s)\epsilon(s)\, ds > 0$ and $\bar{W} = A_+\tau_+ - A_-\tau_-$, and retain a non-Hebbian presynaptic drift $w^{\mathrm{in}} \in \mathbb{R}$ with $w^{\mathrm{out}} = 0$. Then the unclipped averaged additive STDP dynamics obeys

$$
\frac{1}{\eta}\dot{w}_j = \nu\Bigl[w^{\mathrm{in}} + \bar{W}\Bigl(\nu_0 + \nu\sum_{m=1}^N w_m\Bigr) + k_0\, w_j\Bigr].
$$

Consequently:

1. The total weight $W_{\mathrm{tot}} = \sum_{j=1}^N w_j$ satisfies

    $$
    \dot{W}_{\mathrm{tot}} = \eta\nu\bigl[N(w^{\mathrm{in}} + \bar{W}\nu_0) + (N\bar{W}\nu + k_0)W_{\mathrm{tot}}\bigr],
    $$

    which admits a unique linearly stable positive fixed point $W_{\mathrm{tot}}^* > 0$, given by $-N(w^{\mathrm{in}} + \bar{W}\nu_0)$ divided by $N\bar{W}\nu + k_0$, if and only if both $N\bar{W}\nu + k_0 < 0$ (requiring net depression dominance $\bar{W} < 0$, i.e. $A_-\tau_- > A_+\tau_+$) and $w^{\mathrm{in}} + \bar{W}\nu_0 > 0$ (requiring $w^{\mathrm{in}} > -\bar{W}\nu_0 \ge 0$). When $w^{\mathrm{in}} = 0$ and $N\bar{W}\nu + k_0 < 0$, any positive total weight decays without a positive fixed point.

2. On the zero-sum subspace $\{\delta w : \sum_j \delta w_j = 0\}$ ($N \ge 2$), every difference mode satisfies $\delta \dot{w}_j = \eta k_0 \nu\, \delta w_j$ with strictly positive eigenvalue $\eta k_0 \nu > 0$, making any uniform interior equilibrium linearly unstable along $\mathbf{1}^\perp$.

**Derivation.** For independent Poisson inputs, $C_j(s) = w_j \nu\, \epsilon(s)$ for $s > 0$ and $C_j(s) = 0$ for $s < 0$, while $\nu_{\mathrm{post}} = \nu_0 + \nu\sum_m w_m$. Substituting into the Kempter–Gerstner–van Hemmen equation gives the exact affine ODE whose Jacobian $\eta\nu(\bar{W}\nu\mathbf{1}\mathbf{1}^\top + k_0 I_N)$ has eigenvalue $\eta\nu(N\bar{W}\nu + k_0)$ along $\mathbf{1}$ and $(N - 1)$-fold degenerate positive eigenvalue $\eta k_0 \nu > 0$ on $\mathbf{1}^\perp$. In the clipped box-constrained dynamics on $[0, w_{\max}]^N$ studied by Song, Miller, and Abbott (2000), this transverse instability drives synaptic weights into a bimodal distribution clustered near $0$ and $w_{\max}$ while total drive remains regulated.

## Depends on

- [Kempter–Gerstner–van Hemmen averaged STDP weight equation](kempter-gerstner-van-hemmen-averaged-stdp-equation.md)

## Proof depends on

- [Kempter–Gerstner–van Hemmen averaged STDP weight equation](kempter-gerstner-van-hemmen-averaged-stdp-equation.md)

## Sources

- S. Song, K. D. Miller, and L. F. Abbott, "Competitive Hebbian learning through spike-timing-dependent synaptic plasticity," *Nature Neuroscience* 3(9) (2000), 919–926. <https://doi.org/10.1038/78829>
- R. Kempter, W. Gerstner, and J. L. van Hemmen, "Intrinsic stabilization of output rates by spike-based Hebbian learning," *Neural Computation* 13(12) (2001), 2709–2741. <https://doi.org/10.1162/089976601317098501>
