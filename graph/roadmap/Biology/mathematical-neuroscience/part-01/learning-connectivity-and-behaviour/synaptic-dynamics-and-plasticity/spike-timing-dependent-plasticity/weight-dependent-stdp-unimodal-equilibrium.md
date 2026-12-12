# Interior unimodal equilibrium of weight-dependent STDP

Introducing power-law multiplicative soft-bound weight dependence into pair-based STDP creates a unique globally attracting interior fixed point for uncorrelated spike trains whenever the soft-bound exponent is positive.

**Theorem.** Consider the Gütig–Aharonov–Rotter–Sompolinsky power-law weight-dependent STDP rule on $w \in (0, w_{\max})$ ($w_{\max} > 0$) with exponent $\mu \in (0, 1]$ and scaling functions

$$
f_+(w) = \Bigl(1 - \frac{w}{w_{\max}}\Bigr)^\mu, \qquad f_-(w) = \Bigl(\frac{w}{w_{\max}}\Bigr)^\mu,
$$

multiplying the potentiation ($A_+ > 0, \tau_+ > 0$) and depression ($A_- > 0, \tau_- > 0$) branches of the pair-based STDP kernel. Set $\alpha = (A_- \tau_-) / (A_+ \tau_+) > 0$. For uncorrelated stationary pre- and postsynaptic spike trains of positive rates $\nu_{\mathrm{pre}}, \nu_{\mathrm{post}} > 0$, the averaged weight drift is

$$
\dot{w} = \eta\, A_+\tau_+\, \nu_{\mathrm{pre}}\nu_{\mathrm{post}} \left[\Bigl(1 - \frac{w}{w_{\max}}\Bigr)^\mu - \alpha\Bigl(\frac{w}{w_{\max}}\Bigr)^\mu\right].
$$

This ODE has a unique equilibrium in $(0, w_{\max})$, namely

$$
w^* = \frac{w_{\max}}{1 + \alpha^{1/\mu}},
$$

which is globally asymptotically stable on $(0, w_{\max})$ with strictly negative linear restoring rate

$$
\left.\frac{\partial \dot{w}}{\partial w}\right|_{w=w^*} = -\eta\, A_+\tau_+\,\nu_{\mathrm{pre}}\nu_{\mathrm{post}}\, \frac{\mu\,\alpha^{1 - 1/\mu}(1 + \alpha^{1/\mu})^{2 - \mu}}{w_{\max}} < 0.
$$

**Derivation.** Because $u \mapsto (1 - u)^\mu - \alpha u^\mu$ is strictly decreasing on $(0, 1)$, positive as $u \to 0^+$, and negative as $u \to 1^-$, it has the unique zero $u^* = (1 + \alpha^{1/\mu})^{-1}$ with negative derivative everywhere on $(0, 1)$. Evaluating $-\mu[(1 - u^*)^{\mu - 1} + \alpha (u^*)^{\mu - 1}] / w_{\max}$ using $1 - u^* = \alpha^{1/\mu} u^*$ gives the exact restoring rate. In the additive limit $\mu \to 0^+$, $w^*$ collapses to $0$ for $\alpha > 1$ and $w_{\max}$ for $\alpha < 1$. With uncorrelated inputs every weight then goes to the same bound; bimodality under additive STDP comes from input–output correlation, which this page sets to zero.

## Depends on

- [Pair-based spike-timing-dependent plasticity (STDP) learning window](pair-based-stdp-window-and-weight-update.md)
- [Kempter–Gerstner–van Hemmen averaged STDP weight equation](kempter-gerstner-van-hemmen-averaged-stdp-equation.md)

## Proof depends on

- [Pair-based spike-timing-dependent plasticity (STDP) learning window](pair-based-stdp-window-and-weight-update.md)
- [Kempter–Gerstner–van Hemmen averaged STDP weight equation](kempter-gerstner-van-hemmen-averaged-stdp-equation.md)

## Sources

- R. Gütig, R. Aharonov, S. Rotter, and H. Sompolinsky, "Learning input correlations through nonlinear temporally asymmetric Hebbian plasticity," *Journal of Neuroscience* 23(9) (2003), 3697–3714, the homogeneous steady state $\alpha(w^\star/(1 - w^\star))^\mu = 1 + C_0$ of their weight-dependent rule with $C_0 = 0$ (their uncorrelated value $C_0 = 1/(\tau r N)$ vanishes as $N \to \infty$); the page's $\alpha = A_-\tau_-/(A_+\tau_+)$ reparametrizes their single-$\tau$ window. <https://doi.org/10.1523/JNEUROSCI.23-09-03697.2003>
- M. C. W. van Rossum, G. Q. Bi, and G. G. Turrigiano, "Stable Hebbian learning from spike timing-dependent plasticity," *Journal of Neuroscience* 20(23) (2000), 8812–8821. <https://doi.org/10.1523/JNEUROSCI.20-23-08812.2000>
