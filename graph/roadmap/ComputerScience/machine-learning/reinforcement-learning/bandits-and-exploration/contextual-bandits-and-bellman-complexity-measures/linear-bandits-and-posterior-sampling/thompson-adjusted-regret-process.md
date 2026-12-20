# Adjusted regret process for fixed-scale Thompson sampling

Run Gaussian Thompson sampling with fixed scale and parameter $\epsilon$ for $T$ rounds. Write $a(t)$ for the
chosen arm, $a^*(t)$ for an optimal arm and $\Delta_{a(t)}(t)$ for the gap. Use the estimation event $E^\mu(t)$,
saturated set $C(t)$, widths $s_{t,i}$ and multipliers $\ell(T),g(T)$ of the confidence events. Put

$$
p=\frac{1}{4e\sqrt{\pi T^\epsilon}},\qquad
D_t=\Delta_{a(t)}(t)\,\mathbf 1_{E^\mu(t)},
$$

where $\mathbf 1_A$ denotes the indicator of $A$. The adjusted process starts at $Y_0=0$ and has increments

$$
Y_t-Y_{t-1}=D_t
-\frac{g(T)}{p}\,\mathbf 1_{\{a(t)\notin C(t)\}}\,s_{t,a^*(t)}
-\frac{2g(T)^2}{\ell(T)}s_{t,a(t)}
-\frac{2g(T)}{pT^2},\qquad 1\le t\le T.
$$

## Depends on

- [Contextual bandits with a shared linear payoff parameter](shared-parameter-contextual-bandit.md)
- [Gaussian Thompson sampling with a fixed scale](fixed-scale-gaussian-thompson-sampling.md)
- [Confidence events and saturated arms for fixed-scale Thompson sampling](thompson-confidence-and-saturation.md)
- [Indicator function of a set](../../../../../../Algebra/algebraic-identities/indicator-one.md)
- [Real power of a real number](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Real square root](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

None.

## Sources

- S. Agrawal and N. Goyal, [*Thompson Sampling for Contextual Bandits with Linear Payoffs*](https://proceedings.mlr.press/v28/agrawal13.pdf), ICML 2013, PMLR 28(3), §3.2, Definitions 7 and 8 (p. 133, with $D_t$ for the truncated regret).
