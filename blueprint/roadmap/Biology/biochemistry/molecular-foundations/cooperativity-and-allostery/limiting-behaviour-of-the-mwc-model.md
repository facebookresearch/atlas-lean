# Limiting behaviour of the MWC model

In the Monod–Wyman–Changeux model, the relaxed-state fraction runs from $1/(1 + L)$ at zero ligand to $1/(1 + L c^n)$ at saturating ligand, and the saturation curve reduces to a single-site hyperbolic isotherm when $L \to 0^+$, when $L \to \infty$, when $c = 1$, or when $n = 1$.

**Setting.** Work in the [Monod–Wyman–Changeux concerted allosteric model](mwc-concerted-allosteric-model.md) with $n \ge 1$, $L > 0$, $K_R, K_T > 0$, $c = K_R / K_T > 0$, free ligand $x \ge 0$, $\alpha = x / K_R \ge 0$, saturation $Y(\alpha)$, and relaxed-state fraction $p_R(\alpha)$.

**Lemma.**

1. *Saturation endpoints.* $Y(0) = 0$ and $\lim_{\alpha \to \infty} Y(\alpha) = 1$.

2. *Relaxed-state endpoints and dynamic range.*

    $$
    p_R(0) = \frac{1}{1 + L}, \qquad \lim_{\alpha \to \infty} p_R(\alpha) = \frac{1}{1 + L c^n}.
    $$

    When $0 < c < 1$ and $R$ is the active state, these limits are the basal and maximal activities, and the single-molecule dynamic range is $\frac{1}{1 + L c^n} - \frac{1}{1 + L} > 0$ (for $c > 1$ the sign is reversed).

3. *Frozen allosteric equilibrium.* For each fixed $x \ge 0$ ($\alpha = x / K_R$):

    $$
    \lim_{L \to 0^+} Y(\alpha) = \frac{\alpha}{1 + \alpha} = \frac{x}{K_R + x}, \qquad \lim_{L \to \infty} Y(\alpha) = \frac{c\alpha}{1 + c\alpha} = \frac{x}{K_T + x}.
    $$

4. *Equal conformational affinities ($c = 1$).* If $c = 1$, then $Y(\alpha) = \alpha / (1 + \alpha) = x / (K_R + x)$ and $p_R(\alpha) = 1 / (1 + L)$ for every $L > 0$ and $\alpha \ge 0$.

5. *Single-site reduction ($n = 1$).* If $n = 1$, then $Y$ is the hyperbolic isotherm

    $$
    Y(\alpha) = \frac{\alpha(1 + L c)}{(1 + \alpha) + L(1 + c\alpha)} = \frac{x}{K_{\mathrm{eff}} + x}, \qquad K_{\mathrm{eff}} = \frac{1 + L}{1 + L c}\,K_R > 0.
    $$

## Depends on

- [Monod–Wyman–Changeux concerted allosteric model](mwc-concerted-allosteric-model.md)

## Proof depends on

- [Monod–Wyman–Changeux concerted allosteric model](mwc-concerted-allosteric-model.md)
- [MWC Adair representation and saturation identity](mwc-adair-representation-and-saturation-identity.md)

## Proof sketch

Substituting $\alpha = 0$ gives $Y(0) = 0$ and $p_R(0) = 1/(1 + L)$. For $\alpha > 0$, dividing numerator and denominator of $Y(\alpha)$ by $\alpha^n$ gives

$$
Y(\alpha) = \frac{(1 + \alpha^{-1})^{n-1} + L c(c + \alpha^{-1})^{n-1}}{(1 + \alpha^{-1})^n + L(c + \alpha^{-1})^n} \xrightarrow{\alpha \to \infty} \frac{1 + L c^n}{1 + L c^n} = 1,
$$

and writing $p_R(\alpha) = \big(1 + L((1 + c\alpha)/(1 + \alpha))^n\big)^{-1}$ gives $\lim_{\alpha \to \infty} p_R(\alpha) = (1 + L c^n)^{-1}$ since $(1 + c\alpha)/(1 + \alpha) \to c$, proving parts 1 and 2 (where $0 < c < 1$ implies $c^n < 1$ and $1 + L c^n < 1 + L$). For part 3, fixing $\alpha \ge 0$ and letting $L \to 0^+$ yields $\alpha(1 + \alpha)^{n-1}/(1 + \alpha)^n = \alpha/(1 + \alpha)$, while dividing numerator and denominator by $L$ and letting $L \to \infty$ yields $c\alpha(1 + c\alpha)^{n-1}/(1 + c\alpha)^n = c\alpha/(1 + c\alpha)$. Setting $c = 1$ cancels $(1 + L)$ from numerator and denominator of $Y(\alpha)$ and $(1 + \alpha)^n$ from $p_R(\alpha)$, giving part 4. Setting $n = 1$ and $\alpha = x/K_R$ gives $Y = (1 + L c)x / \big((1 + L)K_R + (1 + L c)x\big)$, which equals $x / (K_{\mathrm{eff}} + x)$, proving part 5.

## Sources

- S. Marzen, H. G. Garcia and R. Phillips, "Statistical mechanics of Monod–Wyman–Changeux (MWC) models", *Journal of Molecular Biology* 425(9) (2013), 1433–1460, <https://doi.org/10.1016/j.jmb.2013.03.013> (PMC3786005): section "States and weights in the MWC setting", Eqs. (4)–(5) (one-site MWC activity and occupancy); section "MWC and bacterial chemotaxis", Eq. (8) ($n$-site activity); and section "Model system: nACh receptors", Eqs. (14)–(16) and (18) (two-site basal/maximal open probabilities and dynamic range).
- M. I. Stefan and N. Le Novère, "Cooperative binding", *PLoS Computational Biology* 9(6) (2013), e1003106, <https://doi.org/10.1371/journal.pcbi.1003106> (PMC3699289): section "The MWC Model" (equal-affinity $c = 1$ and $L$-limit behaviour).
