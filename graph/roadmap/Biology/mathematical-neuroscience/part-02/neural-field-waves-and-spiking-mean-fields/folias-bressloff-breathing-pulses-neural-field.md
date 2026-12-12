# Folias-Bressloff breathing pulses in an excitatory neural network

In an excitatory neural field with linear adaptation and a localized input, stationary pulses pinned to the input exist and, as adaptation strengthens, lose stability in a Hopf bifurcation to breathers whose width oscillates, or to a drift instability.

Let $\tau_m u_t = -u + \int_{\mathbb{R}} w(x - y) H\big(u(y,t) - \kappa\big) dy - \beta q + I(x)$, $\tau_q q_t = -q + u$, with even, positive, integrable, decreasing $w$, threshold $\kappa > 0$, adaptation strength $\beta > 0$, time constants $\tau_m, \tau_q > 0$, and a localized even input $I(x) = I_0 e^{-x^2/\sigma^2}$, $I_0, \sigma > 0$. A stationary pulse has $u > \kappa$ exactly on $(-a, a)$.

**Theorem (Folias and Bressloff, 2004).** Under the hypotheses above, a stationary pulse pinned to the input with half-width $a$ exists if and only if $a$ solves the width equation below and the consistency conditions $u > \kappa$ on $(-a, a)$, $u < \kappa$ outside hold for the resulting profile; in particular no such pulse exists when $\kappa(1 + \beta) > \sup_{a > 0}\big(\int_0^{2a} w + I(a)\big)$:

$$
\frac{1}{1 + \beta} \Big( \int_0^{2a} w(y)\, dy + I(a) \Big) = \kappa .
$$

Their linear stability reduces to eigenvalue problems for even (width) and odd (translation) perturbations of the interfaces. For the kernels and parameter slices computed by the authors, the even mode undergoes a Hopf bifurcation at a critical adaptation strength $\beta_c(I_0)$ when $I_0$ exceeds a threshold, producing a breathing pulse, while for weaker inputs the odd mode destabilizes first and the pulse drifts off the input.

## Depends on

- [Pinto-Ermentrout standing pulses under lateral inhibition](pinto-ermentrout-lateral-inhibition-standing-pulses.md)

## Proof depends on

- [Amari's stability criterion for bump widths](../../amari-neural-field-bump-solutions/width-stability.md)
- [Statement of the local Hopf bifurcation theorem on ℝᴺ](../../../systems-biology/regulatory-and-signalling-circuits/three-variable-repressilator/hopf-bifurcation-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Stationary pulses pinned to a localized input with adaptation.
2. Interface eigenvalue problems for even and odd perturbations.
3. Hopf bifurcation to breathers and the competing drift instability.

## Sources

- [S. E. Folias and P. C. Bressloff, *Breathing pulses in an excitatory neural network*, SIAM J. Appl. Dyn. Syst. 3 (2004), 378-407](https://doi.org/10.1137/030602629)
