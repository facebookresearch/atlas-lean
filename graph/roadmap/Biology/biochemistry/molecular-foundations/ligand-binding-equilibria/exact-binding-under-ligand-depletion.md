# Exact equilibrium binding under ligand depletion

When neither binding partner is in large excess, the equilibrium complex concentration of $R + L \rightleftharpoons RL$ is the unique admissible root of a quadratic in the total concentrations, and the hyperbolic isotherm in total ligand is its limit as receptor concentration vanishes at fixed total ligand and dissociation constant.

**Setting.** Work in the closed-system equilibrium of the [one-step mass-action ligand-binding model](one-step-mass-action-binding-model.md) with total receptor $R_T > 0$, total ligand $L_T \ge 0$, and dissociation constant $K_d > 0$. Write $x = [RL]$ and $S = R_T + L_T + K_d$.

**Theorem.**

1. *Existence, uniqueness, and closed forms.* The system $[R] + x = R_T$, $[L] + x = L_T$, $K_d x = [R][L]$ has a unique solution with $[R], [L], x \ge 0$. Its complex concentration is the smaller root of $x^2 - S x + R_T L_T = 0$:

    $$
    x = \frac{S - \sqrt{S^2 - 4 R_T L_T}}{2} = \frac{2 R_T L_T}{S + \sqrt{(R_T - L_T)^2 + K_d(K_d + 2 R_T + 2 L_T)}}.
    $$

    Moreover, $x \in [0, \min(R_T, L_T)]$, $x = 0 \iff L_T = 0$, and $x$ is symmetric in $(R_T, L_T)$.

2. *Negligible-depletion limit.* Holding $L_T \ge 0$ and $K_d > 0$ fixed, the receptor occupancy $x / R_T$ satisfies

    $$
    \lim_{R_T \to 0^+} \frac{x}{R_T} = \frac{L_T}{K_d + L_T},
    $$

    recovering the [equilibrium occupancy of one class of independent binding sites](single-class-binding-isotherm.md) evaluated at total ligand $L_T$.

## Depends on

- [One-step mass-action ligand-binding model](one-step-mass-action-binding-model.md)
- [Equilibrium occupancy of one class of independent binding sites](single-class-binding-isotherm.md)

## Proof depends on

- [One-step mass-action ligand-binding model](one-step-mass-action-binding-model.md)
- [Equilibrium occupancy of one class of independent binding sites](single-class-binding-isotherm.md)

## Proof sketch

Substituting $[R] = R_T - x$ and $[L] = L_T - x$ into $K_d x = [R][L]$ gives $f(x) = x^2 - S x + R_T L_T = 0$ with admissibility condition $0 \le x \le m := \min(R_T, L_T)$. Its discriminant equals $S^2 - 4 R_T L_T = (R_T - L_T)^2 + K_d(K_d + 2 R_T + 2 L_T) > 0$. Since $f(0) = R_T L_T \ge 0$ and $f(m) = -K_d m \le 0$ (strict if $m > 0$), the smaller root lies in $[0, m]$ while the larger root exceeds $S/2 > m$, proving uniqueness and symmetry in $(R_T, L_T)$. At $L_T = 0$, the roots are $0$ and $R_T + K_d$, so $x = 0$; conversely $x = 0$ gives $R_T L_T = 0$ and hence $L_T = 0$. Rationalizing the numerator yields the second formula for $x$; dividing by $R_T$ and letting $R_T \to 0^+$ at fixed $L_T \ge 0$ and $K_d > 0$ sends the denominator $S + \sqrt{S^2 - 4 R_T L_T}$ to $2(L_T + K_d)$, yielding part 2.

## Sources

- I. Jarmoskaite, I. AlSadhan, P. P. Vaidyanathan and D. Herschlag, "How to measure and evaluate binding affinities", *eLife* 9 (2020), e57264, <https://doi.org/10.7554/eLife.57264> (PMC7452723): section "Avoid the titration regime", Eq. (5) (quadratic binding equation for fraction bound) and discussion of the binding and titration regimes.
- E. C. Hulme and M. A. Trevethick, "Ligand binding assays at equilibrium: validation and interpretation", *British Journal of Pharmacology* 161(6) (2010), 1219–1237, <https://doi.org/10.1111/j.1476-5381.2009.00604.x> (PMC3000649): section "The effect of radioligand depletion on tracer association and equilibrium binding", Eq. (3) and partner-symmetry note.
