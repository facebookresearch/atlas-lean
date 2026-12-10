# Monod–Wyman–Changeux concerted allosteric model

In the Monod–Wyman–Changeux (MWC) model, an oligomer with $n$ identical ligand sites undergoes a concerted two-state transition between relaxed ($R$) and tense ($T$) conformations whose internal sites bind independently with dissociation constants $K_R$ and $K_T$, yielding the unnormalized partition function $Z(\alpha) = (1 + \alpha)^n + L(1 + c\alpha)^n$.

**Definition.** Fix an integer site count $n \ge 1$, a positive allosteric equilibrium constant $L > 0$, and positive intrinsic dissociation constants $K_R, K_T > 0$. The **concerted $n$-site MWC model** posits two oligomer conformations $R$ (relaxed) and $T$ (tense) subject to:

1. *Concerted symmetry:* all $n$ subunits occupy the same conformation ($R$ or $T$); no mixed $R/T$ microstates occur.
2. *Within-state independence:* conditioned on conformation $R$ (respectively $T$), the $n$ sites are identical and bind ligand independently with intrinsic dissociation constant $K_R$ (respectively $K_T$).
3. *Unliganded conformational equilibrium:* at zero ligand, $[T_0] / [R_0] = L = e^{-\beta(\varepsilon_T - \varepsilon_R)}$, where $\varepsilon_R, \varepsilon_T$ are the unliganded conformational free energies and $\beta > 0$ is the inverse thermal energy $(k_B T_{\mathrm{abs}})^{-1}$.

For free ligand concentration $x \ge 0$, define the dimensionless concentration and affinity ratio

$$
\alpha = \frac{x}{K_R} \ge 0, \qquad c = \frac{K_R}{K_T} > 0,
$$

so $c\alpha = x / K_T$ (classically $0 < c \le 1$ when $R$ has higher affinity). Relative to $[R_0]$, each microstate with $i$ ligands bound carries weight $\alpha^i$ in $R$ and $L(c\alpha)^i$ in $T$ (so the $i$-liganded species carry aggregate weights $\binom{n}{i}\alpha^i$ in $R$ and $L\binom{n}{i}(c\alpha)^i$ in $T$). The **MWC partition function** (weight sum), **relaxed-state fraction** $p_R(\alpha)$, and **fractional saturation** $Y(\alpha)$ are

$$
Z(\alpha) = (1 + \alpha)^n + L(1 + c\alpha)^n, \qquad p_R(\alpha) = \frac{(1 + \alpha)^n}{(1 + \alpha)^n + L(1 + c\alpha)^n},
$$

$$
Y(\alpha) = \frac{\alpha(1 + \alpha)^{n-1} + L c \alpha(1 + c\alpha)^{n-1}}{(1 + \alpha)^n + L(1 + c\alpha)^n}.
$$

In general, $Y(\alpha)$ (binding saturation) and $p_R(\alpha)$ (conformational state function) are distinct observables; $p_R(\alpha)$ represents fractional activity only under the additional readout assumption that $R$ is active and $T$ is inactive.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Adair binding polynomial and fractional saturation](adair-binding-polynomial.md) and [MWC Adair representation and saturation identity](mwc-adair-representation-and-saturation-identity.md) derive the binomial microstate weights, normalized Adair coefficients, and closed-form saturation formula for $Z(\alpha)$.
- [Limiting behaviour of the MWC model](limiting-behaviour-of-the-mwc-model.md) records the asymptotics in $\alpha$, $L$, $c$, and $n = 1$.
- [Strictly positive cooperativity of the Monod–Wyman–Changeux model](mwc-positive-cooperativity-theorem.md) proves $n_H(\alpha) > 1$ for $n \ge 2$ and $c \neq 1$.
- [Wyman linkage reciprocity and heterotropic MWC allostery](wyman-linkage-and-heterotropic-allostery.md) incorporates heterotropic effectors into $L_{\mathrm{eff}}$.

## Sources

- S. Marzen, H. G. Garcia and R. Phillips, "Statistical mechanics of Monod–Wyman–Changeux (MWC) models", *Journal of Molecular Biology* 425(9) (2013), 1433–1460, <https://doi.org/10.1016/j.jmb.2013.03.013> (PMC3786005): section "States and weights in the MWC setting", Eqs. (2), (4)–(5), and Fig. 2(c) ($L = e^{-\beta\Delta\varepsilon}$ with $\Delta\varepsilon = \varepsilon_I - \varepsilon_A$, matching Eq. (4)); section "MWC and bacterial chemotaxis", Eq. (8) ($n$-site activity); section "The Bohr effect generalized", Eq. (11) (two-site occupancy); and section "Model system: nACh receptors", Eq. (14) (two-site open probability).
- M. I. Stefan and N. Le Novère, "Cooperative binding", *PLoS Computational Biology* 9(6) (2013), e1003106, <https://doi.org/10.1371/journal.pcbi.1003106> (PMC3699289): section "The MWC Model" (concerted assumptions, $L$, $c$, distinction between binding saturation and state function).
- D. Sigg, "A linkage analysis toolkit for studying allosteric networks in ion channels", *Journal of General Physiology* 141(1) (2013), 29–60, <https://doi.org/10.1085/jgp.201210859> (PMC3536525): section "Contracted partition functions (CPFs)", Scheme 1 and Eqs. (12)–(13), and section "The ligand-binding Hill plot for Scheme 1", Eq. (18).
