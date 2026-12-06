# Universal approximation and memory-decay rates for linear RNNs and SSMs

Continuous-time linear state-space functionals densely approximate every linear causal, regular, time-homogeneous functional on $C_0((-\infty, 0])$, with approximation rates governed by the functional's memory decay exponent.

Consider causal, linear, continuous, time-homogeneous sequence functionals $H : C_0((-\infty, 0], \mathbb{R}^d) \to \mathbb{R}$ represented by the Riesz impulse-response kernel $\rho$ as $H(u) = \int_{-\infty}^0 \langle \rho(-s), u(s) \rangle\, ds$, approximated by stable continuous-time linear state-space (linear RNN) functionals

$$
\hat{H}_m(u) = \int_{-\infty}^{0} c^\top e^{-s W} U u(s)\, ds
$$

with state dimension $m \ge 1$ and Hurwitz-stable state matrix $W$ (whose eigenvalues have strictly negative real parts).

Under the regularity hypotheses of Li, Han, E, and Li (2022):

1. **Universal approximation (Theorem 7).** The family of stable linear state-space functionals is dense in the space of continuous, linear, causal, time-homogeneous, regular functionals on $C_0((-\infty, 0], \mathbb{R}^d)$.
2. **Direct and inverse approximation rates and curse of memory (Theorems 10 and 11, Section 4.3).** If the target functional's impulse response decays exponentially at rate $\beta > 0$ (and satisfies the smoothness assumptions of Theorem 10), then a state dimension $m$ suffices to achieve uniform approximation error $O(m^{-\alpha})$ with explicit dependence on $\beta$. Conversely (Theorem 11), any target functional approximable by linear state-space functionals with uniformly bounded spectral gap and bounded weights must exhibit exponential memory decay; correspondingly, for targets whose memory decays only slowly (with decay parameter $\omega \to 0^+$), the upper-bound state-dimension scaling $m = O(\omega \varepsilon^{-1/\omega})$ deteriorates sharply — the **curse of memory**.

## Depends on

- [Continuous-time LTI state-space models and bilinear discretization](continuous-time-lti-state-space-and-discretization.md)
- [Bilinear discretization maps Hurwitz stability to Schur stability](bilinear-discretization-preserves-stability.md)

## Proof depends on

- [Continuous-time LTI state-space models and bilinear discretization](continuous-time-lti-state-space-and-discretization.md)
- [Bilinear discretization maps Hurwitz stability to Schur stability](bilinear-discretization-preserves-stability.md)

## Expansion

A complete expansion formalizes the functional-analytic approximation theory of Li, Han, E, and Li (2022):

1. **Riesz representation of causal time-homogeneous functionals.** Represent $H$ via an $L^1$ impulse response kernel $\rho : [0, \infty) \to \mathbb{R}^d$ under regularity.
2. **Density of exponential sums in $L^1([0, \infty))$ (Theorem 7).** Apply the Müntz–Szász / Stone–Weierstrass theorem after the change of variables $s \mapsto e^{-s}$ to prove density of finite linear combinations of decaying exponentials $c^\top e^{s W} U$ in $L^1([0, \infty))$.
3. **Direct and inverse approximation estimates (Theorems 10 and 11).** Use Jackson-type polynomial approximation in the transformed variable $e^{-\beta s}$ for the direct rate, and deduce the inverse exponential-decay condition under uniform spectral-gap and norm bounds.

## Sources

- Z. Li, J. Han, W. E, and Q. Li, *Approximation and optimization theory for linear continuous-time recurrent neural networks*, Journal of Machine Learning Research 23(42) (2022), 1–85, Theorems 7, 10, and 11 and Section 4.3. <https://jmlr.org/papers/v23/21-0368.html>
