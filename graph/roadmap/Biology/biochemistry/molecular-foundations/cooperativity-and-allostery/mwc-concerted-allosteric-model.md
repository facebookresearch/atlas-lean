# Monod–Wyman–Changeux concerted allosteric model

In the Monod–Wyman–Changeux (MWC) model, an oligomer with $n$ identical ligand sites undergoes a concerted two-state transition between relaxed ($R$) and tense ($T$) conformations whose internal sites bind independently with dissociation constants $K_R$ and $K_T$, yielding the unnormalized partition function $Z(\alpha) = (1 + \alpha)^n + L(1 + c\alpha)^n$.

**Definition.** Fix a site count $n \ge 1$, an allosteric equilibrium constant $L > 0$, intrinsic dissociation constants $K_R, K_T > 0$, an inverse thermal energy $\beta > 0$ (that is, $(k_B T_{\mathrm{abs}})^{-1}$), and unliganded conformational free energies $\varepsilon_R, \varepsilon_T$ with

$$
L = e^{-\beta(\varepsilon_T - \varepsilon_R)}.
$$

A microstate of the oligomer is one conformation for the whole oligomer, relaxed ($R$) or tense ($T$), together with the subset $I$ of its $n$ sites that are occupied; there are no mixed $R/T$ microstates. For free ligand concentration $x \ge 0$, put

$$
\alpha = \frac{x}{K_R}, \qquad c = \frac{K_R}{K_T},
$$

so $c\alpha = x / K_T$. The **concerted $n$-site MWC model** assigns, at every $x \ge 0$:

1. *Microstate weights,* relative to the unliganded $R$ weight $1$, in which the sites bind independently within each conformation: weight $\alpha^{|I|}$ to the $R$ microstate with occupied set $I$, and $L(c\alpha)^{|I|}$ to the $T$ microstate with occupied set $I$. In particular the unliganded $T$ microstate has weight $L$.
2. *Species weights:* for $0 \le i \le n$, the $i$-liganded species carry weights $\binom{n}{i}\alpha^i$ in $R$ and $L\binom{n}{i}(c\alpha)^i$ in $T$.
3. *The MWC partition function* (weight sum), the *relaxed-state fraction* $p_R$ and the *fractional saturation* $Y$:

$$
Z = (1 + \alpha)^n + L(1 + c\alpha)^n, \qquad p_R = \frac{(1 + \alpha)^n}{Z}, \qquad Y = \frac{\alpha(1 + \alpha)^{n-1} + L c \alpha(1 + c\alpha)^{n-1}}{Z}.
$$

Fractional saturation $Y$ is an observable separate from the relaxed-state fraction $p_R$. The definition imposes no activity readout: identifying $p_R$ with fractional activity requires taking $R$ to be active and $T$ inactive.

## Related topics

- [Adair binding polynomial and fractional saturation](adair-binding-polynomial.md) and [MWC Adair representation and saturation identity](mwc-adair-representation-and-saturation-identity.md) derive the binomial microstate weights, normalized Adair coefficients, and closed-form saturation formula for $Z(\alpha)$.
- [Limiting behaviour of the MWC model](limiting-behaviour-of-the-mwc-model.md) records the asymptotics in $\alpha$, $L$, $c$, and $n = 1$.
- [Strictly positive cooperativity of the Monod–Wyman–Changeux model](mwc-positive-cooperativity-theorem.md) proves $n_H(\alpha) > 1$ for $n \ge 2$ and $c \neq 1$.
- [Wyman linkage reciprocity and heterotropic MWC allostery](wyman-linkage-and-heterotropic-allostery.md) incorporates heterotropic effectors into $L_{\mathrm{eff}}$.

## Sources

- S. Marzen, H. G. Garcia and R. Phillips, "Statistical mechanics of Monod–Wyman–Changeux (MWC) models", *Journal of Molecular Biology* 425(9) (2013), 1433–1460, <https://doi.org/10.1016/j.jmb.2013.03.013> (PMC3786005): section "States and weights in the MWC setting", Eqs. (2), (4)–(5), and Fig. 2(c) ($L = e^{-\beta\Delta\varepsilon}$ with $\Delta\varepsilon = \varepsilon_I - \varepsilon_A$, matching Eq. (4)); section "MWC and bacterial chemotaxis", Eq. (8) ($n$-site activity); section "The Bohr effect generalized", Eq. (11) (two-site occupancy); and section "Model system: nACh receptors", Eq. (14) (two-site open probability).
- M. I. Stefan and N. Le Novère, "Cooperative binding", *PLoS Computational Biology* 9(6) (2013), e1003106, <https://doi.org/10.1371/journal.pcbi.1003106> (PMC3699289): section "The MWC Model" (concerted assumptions, $L$, $c$, distinction between binding saturation and state function).
- D. Sigg, "A linkage analysis toolkit for studying allosteric networks in ion channels", *Journal of General Physiology* 141(1) (2013), 29–60, <https://doi.org/10.1085/jgp.201210859> (PMC3536525): section "Contracted partition functions (CPFs)", Scheme 1 and Eqs. (12)–(13), and section "The ligand-binding Hill plot for Scheme 1", Eq. (18).
