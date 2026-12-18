# Fasano-Herrero-Rodrigo theorem on slow and fast invasion waves in the Gatenby-Gawlinski acid-mediated tumour model

For the Gatenby–Gawlinski model of acid-mediated tumour invasion, the small-tumour-diffusivity limit yields slow and fast invasion waves; with the toxicity $a = dK$ of normalized acid, healthy cells cannot coexist behind the front when $a \ge 1$, and an interstitial gap appears only for $a > 2$.

Consider the nondimensional Gatenby–Gawlinski system $N_t = N(1 - N) - dLN$, $T_t = T(1 - T/K) + \beta\,\nabla\cdot((1 - N)\nabla T)$, $L_t = r(T - L) + \Delta L$ on $\mathbb{R}$ for normal cells $N$, tumour cells $T$ and excess $\mathrm{H}^+$ ions $L$, with positive parameters $d, K, \beta, r$. Normalizing $w = T/K$ and $\ell = L/K$ gives the form of the source with tumour carrying capacity and acid level one and healthy-cell toxicity $a = dK$. Consider travelling waves $(N, T, L)(x - ct)$ connecting the healthy state $(1, 0, 0)$ ahead of the front to an invaded state behind it.

**Theorem (Fasano–Herrero–Rodrigo 2009).** Under the hypotheses above, in the singular limit $\beta \to 0$ the source constructs, by singular perturbation and matched asymptotic expansions, two families of travelling waves, slow and fast, with

$$
\lim_{\beta \to 0} c_{\mathrm{slow}}(\beta) = 0, \qquad \liminf_{\beta \to 0} c_{\mathrm{fast}}(\beta) > 0 ,
$$

and leading-order speeds computed from the reduced problems. Behind the front the homogeneous states with $T = L = K$ are $(0, K, K)$ and, only when $a < 1$, the positive coexistence state $(1 - a, K, K)$, so there is no positive healthy-cell state behind the front for $a \ge 1$; at $a = 1$ the healthy-cell equation there is $N_t = -N^2$, and for $a > 1$ its linear growth rate $1 - a$ is negative. The interstitial acellular gap between the healthy and tumour fronts is a separate phenomenon: the source's analysis (§3.5, Eq. (3.17), Proposition 3.1) places it at $a > 2$ and shows that it disappears for $0 < a \le 2$, so for $1 < a \le 2$ there is no far-field coexistence and no gap. These waves are asymptotic constructions in the limit $\beta \to 0$.

## Depends on

None.

## Proof depends on

- [Kolmogorov–Petrovsky–Piskunov: fronts exist at every speed $c \ge 2\sqrt{rD}$](../../../../Biology/pattern-formation/fisher-kpp-travelling-waves/exists-is-front-of-le.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Acid-mediated invasion system, its normalization and the far-field states
2. Singular perturbation structure of the travelling-wave problem as the tumour diffusivity vanishes
3. Matched asymptotic construction of slow and fast wave families and the gap threshold a = 2

## Sources

- [A. Fasano, M. A. Herrero and M. R. Rodrigo, *Slow and fast invasion waves in a model of acid-mediated tumour growth*, Math. Biosci. 220 (2009), 45-56](https://doi.org/10.1016/j.mbs.2009.04.001)
