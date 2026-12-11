# Universal approximation and memory-decay rates for linear RNNs and SSMs

Continuous-time linear state-space functionals densely approximate every linear causal, regular, time-homogeneous functional on $C_0((-\infty, 0])$, with approximation rates governed by the smoothness and exponential decay of its step responses.

Consider causal, linear, continuous, time-homogeneous sequence functionals $H : C_0((-\infty, 0], \mathbb{R}^d) \to \mathbb{R}$ represented by the Riesz impulse-response kernel $\rho$ as $H(u) = \int_{-\infty}^0 \langle \rho(-s), u(s) \rangle\, ds$, approximated by stable continuous-time linear state-space (linear RNN) functionals

$$
\hat{H}_m(u) = \int_{-\infty}^{0} c^\top e^{-s W} U u(s)\, ds
$$

with state dimension $m \ge 1$ and Hurwitz-stable state matrix $W$ (whose eigenvalues have strictly negative real parts).

Under the regularity hypotheses of Li, Han, E, and Li (2022):

1. **Universal approximation (Theorem 7).** The family of stable linear state-space functionals is dense in the space of continuous, linear, causal, time-homogeneous, regular functionals on $C_0((-\infty, 0], \mathbb{R}^d)$.
For $i = 1, \dots, d$ let $y_i(t) = H_t(\mathbf{e}_i)$ be the response of the target to the constant step input $\mathbf{e}_i$, and measure approximation in the operator norm $\sup_t \sup_{\|x\| \le 1} |H_t(x) - \hat{H}_t(x)|$.

2. **Direct approximation rate (Theorem 10).** If there are $\alpha \in \mathbb{N}_+$ and $\beta, \gamma > 0$ such that each $y_i \in C^{(\alpha + 1)}$ and, for $k = 1, \dots, \alpha + 1$, $e^{\beta t} y_i^{(k)}(t) \to 0$ as $t \to \infty$ and $\sup_{t \ge 0} |e^{\beta t} y_i^{(k)}(t)| / \beta^k \le \gamma$, then for every $m$ there is a width-$m$ linear RNN with $\sup_t \|H_t - \hat{H}_t\| \le C(\alpha) \gamma d / (\beta m^\alpha)$, where $C(\alpha)$ depends only on $\alpha$.
3. **Inverse theorem (Theorem 11).** If each $y_i \in C^{(\alpha + 1)}$ and width-$m$ linear RNNs with parameters bounded uniformly in $m$ satisfy $\lim_{m \to \infty} \sup_{t \ge 0} |\hat{y}_{i,m}^{(k)}(t) - y_i^{(k)}(t)| = 0$ for $k = 1, \dots, \alpha + 1$, and the largest real parts $w_m$ of the eigenvalues of their state matrices satisfy $\limsup_m w_m < -\beta$ for some $\beta > 0$, then $e^{\beta t} y_i^{(k)}(t) \to 0$ as $t \to \infty$ for all $i$ and $k = 1, \dots, \alpha + 1$.

## Depends on

- [Continuous-time LTI state-space models and bilinear discretization](continuous-time-lti-state-space-and-discretization.md)
- [Eigenvalues of the bilinear discretization](bilinear-discretization-preserves-stability.md)

## Proof depends on

- [Continuous-time LTI state-space models and bilinear discretization](continuous-time-lti-state-space-and-discretization.md)
- [Eigenvalues of the bilinear discretization](bilinear-discretization-preserves-stability.md)

## Expansion

A complete expansion formalizes the functional-analytic approximation theory of Li, Han, E, and Li (2022):

1. **Riesz representation of causal time-homogeneous functionals.** Represent $H$ via an $L^1$ impulse response kernel $\rho : [0, \infty) \to \mathbb{R}^d$ under regularity.
2. **Density of exponential sums in $L^1([0, \infty))$ (Theorem 7).** Apply the Müntz–Szász / Stone–Weierstrass theorem after the change of variables $s \mapsto e^{-s}$ to prove density of finite linear combinations of decaying exponentials $c^\top e^{s W} U$ in $L^1([0, \infty))$.
3. **Direct and inverse approximation estimates (Theorems 10 and 11).** Use Jackson-type polynomial approximation in the transformed variable $e^{-\beta s}$ for the direct rate, and deduce the inverse exponential-decay condition under uniform spectral-gap and norm bounds.

## Remarks

Li, Han, E and Li, Section 4.3 (the curse of memory): for a target with $d = 1$ and impulse response $\rho(t) \sim t^{-(1 + \omega)}$, no $\beta > 0$ satisfies the decay hypothesis of Theorem 10, and truncating in time before applying Theorem 10 gives a state dimension growing like $\varepsilon^{-1/\omega}$, which deteriorates as $\omega \to 0^+$.

## Sources

- Z. Li, J. Han, W. E, and Q. Li, *Approximation and optimization theory for linear continuous-time recurrent neural networks*, Journal of Machine Learning Research 23(42) (2022), 1–85, Theorems 7, 10, and 11 and Section 4.3. <https://jmlr.org/papers/v23/21-0368.html>
