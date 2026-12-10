# Employment shares along the aggregate balanced growth path

In the setting of [Aggregate balanced growth with structural change](aggregate-balanced-growth-with-structural-change.md) (constant
TFP growth rates, Cobb–Douglas $F$, $\varepsilon \ne 1$), let $\theta = 1$ and consider its aggregate balanced growth path,
$k = \hat kA_m^{1/(1-\alpha)}$ and $c = \hat cA_m^{1/(1-\alpha)}$, with the statically efficient sectoral allocation. Let
$\hat\sigma = 1 - c/y$, the saving rate on this path. Suppose $\varepsilon < 1$; the page assumes that a single sector $l$ has the smallest TFP growth
rate and that $l \ne m$. Then:

1. The saving rate and the employment shares are

    $$\hat\sigma = \frac{\alpha(\delta + \nu + g_m)}{\delta + \nu + \rho + g_m},\qquad n_i = \frac{x_i}{X}(1 - \hat\sigma)\ (i \ne m),\qquad n_m = \frac{x_m}{X}(1 - \hat\sigma) + \hat\sigma .$$

2. $n_l$ is strictly increasing.
3. Each consumption sector $i \notin \{l, m\}$ is hump-shaped or declining: if $\gamma_i < \bar\gamma(0)$, $n_i$ strictly increases up to
   the unique $t^* > 0$ with $\bar\gamma(t^*) = \gamma_i$ and strictly decreases afterwards; otherwise $n_i$ is strictly decreasing on $(0, \infty)$.
   Manufacturing employment $n_m$, too, is either hump-shaped or declines monotonically.

4. As $t \to \infty$, $\bar\gamma \to \gamma_l$, $n_l \to 1 - \hat\sigma$, $n_m \to \hat\sigma$, and $n_i \to 0$ for every other $i$.

The same holds for $\varepsilon > 1$ when $l$ is the single sector with the largest TFP growth rate, with $\gamma_i < \bar\gamma(0)$ in part 3
replaced by $\gamma_i > \bar\gamma(0)$.

*Proof.* Part 1: on the path, $c/y = \hat c/\hat k^\alpha$ and $\hat c = \hat k^\alpha - (g_m + \delta + \nu)\hat k$, so

$$\hat\sigma = (g_m + \delta + \nu)\hat k^{1-\alpha} = \alpha(g_m + \delta + \nu)/(\rho + \delta + \nu + g_m) .$$

For $i \ne m$, static efficiency gives
$c_i = A_in_ik^\alpha$, and $p_ic_i = x_ip_mc_m$ with $p_i/p_m = A_m/A_i$ and $c = c_mX$ gives $c_i = (A_i/A_m)(x_i/X)c$; as $y = A_mk^\alpha$,
$n_i = (x_i/X)(c/y)$, and $n_m = 1 - \sum_{i \ne m} n_i$ with $x_m = 1$.

Since $c/y$ is constant,

$$\dot n_i/n_i = \dot x_i/x_i - \dot X/X = (1 - \varepsilon)(\bar\gamma - \gamma_i)$$

for $i \ne m$. For $j \ne l$,

$$x_j/x_l = (\omega_j/\omega_l)^\varepsilon\,(A_l(0)/A_j(0))^{1-\varepsilon}\,e^{(1 - \varepsilon)(\gamma_l - \gamma_j)t} \to 0$$

because
$\gamma_j > \gamma_l$ and $\varepsilon < 1$; so $x_l/X \to 1$, every other weight tends to $0$, and $\bar\gamma \to \gamma_l$. By part 2 of the aggregate
page $\bar\gamma$ is strictly decreasing, so $\bar\gamma(t) > \gamma_l$ for all $t$; hence $\dot n_l > 0$ (part 2). For $i \notin \{l, m\}$, $\gamma_i > \gamma_l$,
so $\bar\gamma - \gamma_i$ is strictly decreasing with a negative limit: it changes sign once, at $t^*$, if $\bar\gamma(0) > \gamma_i$, and is
negative on $(0, \infty)$ otherwise (part 3). Part 4 follows from the limits of the weights and part 1. For $\varepsilon > 1$ the weight
ratios $x_j/x_l$ again tend to $0$ because now $\gamma_j < \gamma_l$, $\bar\gamma$ is strictly increasing, and all signs flip together. $\square$

## Depends on

- [Multisector economy with different TFP growth rates](multisector-economy-with-different-tfp-growth.md)
- [Aggregate balanced growth with structural change](aggregate-balanced-growth-with-structural-change.md)

## Proof depends on

- [Aggregate balanced growth with structural change](aggregate-balanced-growth-with-structural-change.md)

## Sources

- L. R. Ngai and C. A. Pissarides, "Structural change in a multisector model of growth", *American Economic Review* 97(1):429–443, 2007, <https://doi.org/10.1257/000282807780323460>:
    - Section 2: equations (13)–(14) and (18)–(19) of the accepted manuscript;
    - Section 3: Proposition 5 and the paragraph after it;
    - Appendix: Lemma A3.
