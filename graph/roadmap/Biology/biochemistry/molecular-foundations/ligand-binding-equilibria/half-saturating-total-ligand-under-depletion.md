# Half-saturating total ligand under depletion

Under ligand depletion in the closed one-step binding model, the total ligand concentration yielding half-maximal receptor occupancy is $K_d + R_T/2$, and the ligand depletion equals $R_T/(2 K_d + R_T)$ at half-saturation and approaches $R_T/(K_d + R_T)$ as total ligand vanishes.

**Setting.** Work in the closed-system equilibrium of the [one-step mass-action ligand-binding model](one-step-mass-action-binding-model.md) with total receptor $R_T > 0$, total ligand $L_T \ge 0$, dissociation constant $K_d > 0$, unique admissible complex concentration $x = [RL]$ from [exact equilibrium binding under ligand depletion](exact-binding-under-ligand-depletion.md), and depletion $\delta = x / L_T$ for $L_T > 0$.

**Lemma.**

1. *Half-saturating total ligand.* Half occupancy $x = R_T/2$ holds if and only if $L_T = \mathrm{EC}_{50}$, where

    $$
    \mathrm{EC}_{50} = K_d + \frac{R_T}{2},
    $$

    so equivalently $K_d = \mathrm{EC}_{50} - R_T/2$ and $\mathrm{EC}_{50}/K_d = 1 + R_T/(2 K_d)$.

2. *Free ligand and depletion at half-saturation.* When $L_T = \mathrm{EC}_{50}$, the free ligand concentration equals $[L] = K_d$ and the ligand depletion is

    $$
    \delta\big|_{L_T = \mathrm{EC}_{50}} = \frac{R_T}{2 K_d + R_T}.
    $$

3. *Low-ligand depletion limit.* Holding $R_T > 0$ and $K_d > 0$ fixed,

    $$
    \lim_{L_T \to 0^+} \delta = \frac{R_T}{K_d + R_T}.
    $$

## Depends on

- [One-step mass-action ligand-binding model](one-step-mass-action-binding-model.md)
- [Exact equilibrium binding under ligand depletion](exact-binding-under-ligand-depletion.md)
- [Equilibrium occupancy of one class of independent binding sites](single-class-binding-isotherm.md)

## Proof depends on

- [Exact equilibrium binding under ligand depletion](exact-binding-under-ligand-depletion.md)
- [Equilibrium occupancy of one class of independent binding sites](single-class-binding-isotherm.md)

## Proof sketch

If $x = R_T/2$, then $[R] = R_T - x = R_T/2 > 0$, so $K_d x = [R][L]$ gives $[L] = K_d$ (matching [equilibrium occupancy of one class of independent binding sites](single-class-binding-isotherm.md)) and ligand conservation gives $L_T = [L] + x = K_d + R_T/2$. Conversely, when $L_T = K_d + R_T/2$, the triple $([R], [L], x) = (R_T/2, K_d, R_T/2)$ satisfies all equilibrium equations and nonnegativity, so uniqueness from [exact equilibrium binding under ligand depletion](exact-binding-under-ligand-depletion.md) forces $x = R_T/2$, proving part 1 and part 2 via $\delta = (R_T/2)/(K_d + R_T/2) = R_T/(2 K_d + R_T)$. For part 3, whenever $L_T > 0$, we have $x \in (0, \min(R_T, L_T)]$ and $[R] = R_T - x > 0$ (since $x = R_T$ would force $K_d R_T = 0$, impossible); substituting $[L] = K_d x / [R]$ into $L_T = [L] + x$ yields $\delta = x/L_T = [R]/(K_d + [R])$. Since $0 \le x \le L_T$, letting $L_T \to 0^+$ gives $x \to 0$, $[R] \to R_T$, and $\delta \to R_T/(K_d + R_T)$.

## Sources

- E. C. Hulme and M. A. Trevethick, "Ligand binding assays at equilibrium: validation and interpretation", *British Journal of Pharmacology* 161(6) (2010), 1219–1237, <https://doi.org/10.1111/j.1476-5381.2009.00604.x> (PMC3000649): section "The effect of radioligand depletion on tracer association and equilibrium binding" ($\mathrm{EC}_{50} = K_d + [R_T]/2$, $\delta = [R_T]/(2 K_d + [R_T])$ at $\mathrm{EC}_{50}$, and low-ligand limit $[R_T]/(K_d + [R_T])$).
