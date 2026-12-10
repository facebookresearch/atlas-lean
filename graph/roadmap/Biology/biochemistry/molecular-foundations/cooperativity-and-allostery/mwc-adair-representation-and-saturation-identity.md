# MWC Adair representation and saturation identity

Summing the independent-site microstate weights within the $R$ and $T$ conformations of the concerted $n$-site MWC model yields the binomial partition function $Z(\alpha) = (1 + \alpha)^n + L(1 + c\alpha)^n$, whose normalization $Z(\alpha)/(1 + L)$ is an Adair binding polynomial with closed-form fractional saturation $Y(\alpha)$.

**Setting.** Work in the [Monod–Wyman–Changeux concerted allosteric model](mwc-concerted-allosteric-model.md) with $n \ge 1$, $L > 0$, $K_R, K_T > 0$, $x \ge 0$, $\alpha = x/K_R$, and $c = K_R/K_T > 0$.

**Lemma.**

1. *Binomial state weights and normalized Adair polynomial.* Summing the microstate weights $\alpha^{|I|}$ (in $R$) and $L(c\alpha)^{|I|}$ (in $T$) over all subsets $I \subseteq \{1, \dots, n\}$ yields $Z(\alpha) = (1 + \alpha)^n + L(1 + c\alpha)^n$ with $Z(0) = 1 + L$. Dividing by $1 + L$ produces the normalized [Adair binding polynomial](adair-binding-polynomial.md)

    $$
    P_{\mathrm{MWC}}(x) = \frac{Z(x / K_R)}{1 + L} = \sum_{i=0}^n \beta_i x^i, \qquad \beta_i = \frac{1}{1 + L}\binom{n}{i}\big(K_R^{-i} + L\,K_T^{-i}\big),
    $$

    with $\beta_0 = 1$, $\beta_i > 0$ for every $i = 0, \dots, n$, and unchanged species fractions $p_i(x) = \binom{n}{i}(\alpha^i + L(c\alpha)^i)/Z(\alpha)$.

2. *Closed-form fractional saturation.* For every $x \ge 0$ ($\alpha = x/K_R \ge 0$),

    $$
    Y(\alpha) = \frac{\alpha(1 + \alpha)^{n-1} + L c \alpha(1 + c\alpha)^{n-1}}{(1 + \alpha)^n + L(1 + c\alpha)^n},
    $$

    and for $\alpha > 0$, $Y(\alpha) = \frac{\alpha}{n}\,\frac{d\ln Z(\alpha)}{d\alpha}$.

## Depends on

- [Adair binding polynomial and fractional saturation](adair-binding-polynomial.md)
- [Monod–Wyman–Changeux concerted allosteric model](mwc-concerted-allosteric-model.md)

## Proof depends on

- [Adair cumulative, stepwise, and independent-site constants](adair-cumulative-stepwise-and-independent-site-constants.md)
- [Mean occupancy as a logarithmic derivative of the binding polynomial](mean-occupancy-as-logarithmic-derivative.md)

## Proof sketch

Within each conformation the $n$ sites are identical and independent with microscopic association constants $K_R^{-1}$ (in $R$) and $K_T^{-1}$ (in $T$), so [Adair cumulative, stepwise, and independent-site constants](adair-cumulative-stepwise-and-independent-site-constants.md) gives total $i$-liganded weights $\binom{n}{i}(x/K_R)^i = \binom{n}{i}\alpha^i$ in $R$ and $L\binom{n}{i}(x/K_T)^i = L\binom{n}{i}(c\alpha)^i$ in $T$. Summing over $i = 0, \dots, n$ by the binomial theorem gives $Z(\alpha) = (1 + \alpha)^n + L(1 + c\alpha)^n$ with $Z(0) = 1 + L > 0$. Dividing by $1 + L$ preserves every species fraction and exhibits $\beta_i = \binom{n}{i}(K_R^{-i} + L K_T^{-i})/(1 + L) > 0$ with $\beta_0 = 1$, proving part 1. For part 2, since $Z(\alpha) = (1 + L) P_{\mathrm{MWC}}(K_R \alpha)$ differs from $P_{\mathrm{MWC}}$ by a positive constant factor, [mean occupancy as a logarithmic derivative](mean-occupancy-as-logarithmic-derivative.md) gives $Y(\alpha) = \frac{\alpha}{n} Z'(\alpha)/Z(\alpha)$ for $\alpha > 0$, and differentiating $Z(\alpha) = (1 + \alpha)^n + L(1 + c\alpha)^n$ yields $Z'(\alpha) = n(1 + \alpha)^{n-1} + n L c(1 + c\alpha)^{n-1}$ (which also matches $Y(0) = 0$ at $\alpha = 0$).

## Sources

- S. Marzen, H. G. Garcia and R. Phillips, "Statistical mechanics of Monod–Wyman–Changeux (MWC) models", *Journal of Molecular Biology* 425(9) (2013), 1433–1460, <https://doi.org/10.1016/j.jmb.2013.03.013> (PMC3786005): section "States and weights in the MWC setting", Eqs. (2) and (5); section "MWC and bacterial chemotaxis", Eq. (8); and section "The Bohr effect generalized", Eq. (11).
- D. Sigg, "A linkage analysis toolkit for studying allosteric networks in ion channels", *Journal of General Physiology* 141(1) (2013), 29–60, <https://doi.org/10.1085/jgp.201210859> (PMC3536525): section "Contracted partition functions (CPFs)", Eq. (12), and section "The ligand-binding Hill plot for Scheme 1", Eq. (18) (binomial expansion of the MWC partition function and $\langle k \rangle = \partial \ln Z / \partial \ln K$).
