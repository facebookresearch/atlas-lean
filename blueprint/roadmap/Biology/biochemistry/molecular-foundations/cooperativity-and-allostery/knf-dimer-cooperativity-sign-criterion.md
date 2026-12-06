# Cooperativity sign criterion and Hill coefficient of the KNF dimer

For the Koshland–Némethy–Filmer dimer, the local Hill slope at every positive ligand concentration is greater than, equal to, or less than $1$ according as $K_{BB}$ is greater than, equal to, or less than $K_{AB}^2$, with half-saturation Hill coefficient $2 / (1 + K_{AB} / \sqrt{K_{BB}})$.

**Setting.** Let $P_{\mathrm{KNF}}(x) = 1 + 2 a x + b x^2$ be the KNF dimer binding polynomial with $a = K_s K_t K_{AB} > 0$ and $b = K_s^2 K_t^2 K_{BB} > 0$, where $K_s, K_t, K_{AB}, K_{BB} > 0$. For $x > 0$, let $i \in \{0, 1, 2\}$ denote the bound-ligand count under weights $(1, 2 a x, b x^2) / P_{\mathrm{KNF}}(x)$, let $Y(x) = \mathbb{E}[i] / 2$ be the fractional saturation, and let $n_H(x) = \operatorname{Var}(i) / (2 Y(x)(1 - Y(x)))$ be the local Hill slope.

**Theorem (KNF dimer cooperativity dichotomy).** For every free ligand concentration $x > 0$:

1. The occupancy variance excess over the independent-site binomial variance satisfies

$$\operatorname{Var}(i) - 2 Y(1 - Y) = \frac{2 x^2 (b - a^2)}{P_{\mathrm{KNF}}(x)^2} = \frac{2 x^2 K_s^2 K_t^2 (K_{BB} - K_{AB}^2)}{P_{\mathrm{KNF}}(x)^2}.$$

2. Consequently, for every $x > 0$:
   - $n_H(x) > 1$ (positive cooperativity) if and only if $K_{BB} > K_{AB}^2$;
   - $n_H(x) = 1$ (independent sites) if and only if $K_{BB} = K_{AB}^2$;
   - $n_H(x) < 1$ (negative cooperativity) if and only if $K_{BB} < K_{AB}^2$.

3. Half-saturation $Y(x_{1/2}) = 1/2$ occurs uniquely at $x_{1/2} = b^{-1/2} = (K_s K_t \sqrt{K_{BB}})^{-1}$, where the Hill coefficient equals

$$n_H(x_{1/2}) = \frac{2}{1 + K_{AB} / \sqrt{K_{BB}}} \in (0, 2).$$

Thus, unlike the concerted MWC model, the sequential KNF model accommodates both positive and negative cooperativity.

## Depends on

- [Koshland–Némethy–Filmer sequential allosteric model](knf-sequential-allosteric-model.md)
- [Hill slope as a ratio of occupancy variances](hill-slope-as-variance-ratio.md)
- [Strictly positive cooperativity of the Monod–Wyman–Changeux model](mwc-positive-cooperativity-theorem.md)

## Proof depends on

- [Koshland–Némethy–Filmer sequential allosteric model](knf-sequential-allosteric-model.md)
- [Hill slope as a ratio of occupancy variances](hill-slope-as-variance-ratio.md)
- [Mean occupancy as a logarithmic derivative of the binding polynomial](mean-occupancy-as-logarithmic-derivative.md)

## Sources

- D. E. Koshland, G. Némethy, and D. Filmer, "Comparison of Experimental Binding Data and Theoretical Models in Proteins Containing Subunits", *Biochemistry* 5(1) (1966), 365–385, Sec. "Sequential Model". <https://doi.org/10.1021/bi00865a047>
