# Competitive binding shift and the Cheng–Prusoff relation

When two ligands compete mutually exclusively for a single class of receptor sites, the competitor multiplies the tracer's apparent dissociation constant by $1 + [A]/K_A$, and at any fixed positive free tracer concentration the unique half-inhibitory free competitor concentration is $\mathrm{IC}_{50} = K_A(1 + [L]/K_L)$.

**Setting.** Work in the [two-ligand competitive mass-action binding model](two-ligand-competitive-binding-model.md) with total receptor $R_T > 0$, positive dissociation constants $K_L, K_A > 0$, free concentrations $[R], [L], [A] \ge 0$, equilibrium complexes $[RL], [RA] \ge 0$, apparent dissociation constant $K_{L, \mathrm{app}}([A]) = K_L(1 + [A]/K_A)$, and $B([A]) = [RL]$.

**Theorem.**

1. *Competitive occupancy shift.* For all $[L], [A] \ge 0$, the fractional occupancy by $L$ is uniquely determined as

    $$
    \frac{[RL]}{R_T} = \frac{[L]}{[L] + K_L\big(1 + [A]/K_A\big)} = \frac{[L]}{[L] + K_{L, \mathrm{app}}([A])}.
    $$

    Thus at fixed free $[A] \ge 0$, the $L$ saturation curve is the [equilibrium occupancy of one class of independent binding sites](single-class-binding-isotherm.md) with dissociation constant $K_{L, \mathrm{app}}([A])$, a parallel shift by $\ln(1 + [A]/K_A)$ on a logarithmic concentration axis.

2. *Cheng–Prusoff relation.* Fix a positive free tracer concentration $[L] > 0$. Then $B : [0, \infty) \to (0, R_T)$ is strictly decreasing, and $B([A]) = \frac{1}{2} B(0)$ holds for a unique $[A] \ge 0$, namely

    $$
    [A] = \mathrm{IC}_{50} = K_A\left(1 + \frac{[L]}{K_L}\right), \qquad \text{equivalently} \qquad K_A = \frac{\mathrm{IC}_{50}}{1 + [L]/K_L}.
    $$

3. *Affinity-ratio (Schild-type) identity.* For every $[A] > 0$ and any reference concentration $c^\circ > 0$,

    $$
    \ln\!\left(\frac{K_{L, \mathrm{app}}([A])}{K_L} - 1\right) = \ln\frac{[A]}{c^\circ} - \ln\frac{K_A}{c^\circ},
    $$

    a linear function of $\ln([A]/c^\circ)$ with slope $1$.

## Depends on

- [Two-ligand competitive mass-action binding model](two-ligand-competitive-binding-model.md)
- [Equilibrium occupancy of one class of independent binding sites](single-class-binding-isotherm.md)

## Proof depends on

- [Two-ligand competitive mass-action binding model](two-ligand-competitive-binding-model.md)
- [Equilibrium occupancy of one class of independent binding sites](single-class-binding-isotherm.md)

## Remarks

Parts 1–3 are formulated in terms of **free** ligand concentrations $[L]$ and $[A]$; if total concentrations are substituted when ligand depletion is non-negligible, additional depletion corrections apply (such as the Goldstein–Barrett correction discussed in Hulme and Trevethick, Section "Binding properties of unlabelled ligands..."). At $[L] = 0$, $B([A]) = 0$ identically, so no half-inhibitory concentration is defined.

## Proof sketch

Substituting $[RL] = [R][L]/K_L$ and $[RA] = [R][A]/K_A$ into $[R] + [RL] + [RA] = R_T$ yields $[R](1 + [L]/K_L + [A]/K_A) = R_T$, and multiplying $[RL]/R_T = ([L]/K_L)/(1 + [L]/K_L + [A]/K_A)$ top and bottom by $K_L$ gives part 1. For $[L] > 0$, the denominator $[L] + K_L + (K_L/K_A)[A]$ is positive and strictly increasing in $[A]$, so $B([A])$ is strictly decreasing; solving $B([A]) = \frac{1}{2} B(0)$ gives $[L] + K_L + (K_L/K_A)[A] = 2([L] + K_L)$, i.e. $[A] = K_A(1 + [L]/K_L)$, proving part 2. For $[A] > 0$, $K_{L, \mathrm{app}}([A])/K_L - 1 = [A]/K_A > 0$, and taking logarithms yields part 3.

## Sources

- E. C. Hulme and M. A. Trevethick, "Ligand binding assays at equilibrium: validation and interpretation", *British Journal of Pharmacology* 161(6) (2010), 1219–1237, <https://doi.org/10.1111/j.1476-5381.2009.00604.x> (PMC3000649): Introduction ($K_i = \mathrm{IC}_{50}/(1 + [L]/K_{dL})$) and section "Binding properties of unlabelled ligands derived from modulation of the receptor-specific binding of the radiolabelled ligand" (Eq. (6), $K_{dL,\mathrm{app}}/K_{dL} = 1 + [A]/K_{dA}$, parallel log-shift, Cheng–Prusoff relation, and Figure 5 affinity-ratio plot).
- O. Arunlakshana and H. O. Schild, "Some quantitative uses of drug antagonists", *British Journal of Pharmacology and Chemotherapy* 14(1) (1959), 48–58, <https://doi.org/10.1111/j.1476-5381.1959.tb00928.x> (PMC1481829, abstract: competitive mass-law binding hypothesis).
