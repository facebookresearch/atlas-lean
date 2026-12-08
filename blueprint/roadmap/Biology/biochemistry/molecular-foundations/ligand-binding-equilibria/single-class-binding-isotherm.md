# Equilibrium occupancy of one class of independent binding sites

For one-step binding $R + L \rightleftharpoons RL$, the equilibrium fraction of receptor sites occupied is the hyperbolic (Langmuir) function $[L]/(K_d + [L])$ of the free ligand concentration, and it equals one half exactly when the free ligand concentration equals the dissociation constant $K_d$.

**Setting.** Work in the equilibrium [one-step mass-action ligand-binding model](one-step-mass-action-binding-model.md) with total receptor $R_T > 0$, dissociation constant $K_d > 0$ (association constant $K = 1/K_d$), free ligand $[L] \ge 0$, and equilibrium concentrations $[R], [RL] \ge 0$ solving $K_d [RL] = [R][L]$ and $[R] + [RL] = R_T$.

**Lemma.** The fractional occupancy $\theta = [RL]/R_T$ is uniquely determined by $[L]$ and $K_d$ as

$$
\theta([L]) = \frac{[RL]}{R_T} = \frac{[L]}{K_d + [L]} = \frac{K[L]}{1 + K[L]}.
$$

Moreover:

1. $\theta(0) = 0$, $\theta$ is strictly increasing on $[0, \infty)$, and $\lim_{[L] \to \infty} \theta([L]) = 1$;
2. $\theta([L]) = 1/2$ if and only if $[L] = K_d$;
3. for every $[L] \ge 0$, $\theta([L])$ agrees with the [Hill response function](../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md) $h([L])$ at Hill coefficient $n = 1$ and half-saturation constant $K_d$ (using $x^1 = x$ for $x \ge 0$, including $0^1 = 0$).

## Depends on

- [One-step mass-action ligand-binding model](one-step-mass-action-binding-model.md)
- [Hill response function](../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md)

## Proof depends on

- [One-step mass-action ligand-binding model](one-step-mass-action-binding-model.md)
- [Hill response function](../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md)

## Remarks

The argument $[L]$ is the **free** ligand concentration; when total ligand $L_T$ is prescribed and binding depletes the ligand, the exact equilibrium is given by [exact equilibrium binding under ligand depletion](exact-binding-under-ligand-depletion.md). The lemma governs site occupancy; a measured downstream response need not be proportional to occupancy.

## Proof sketch

Substituting $[RL] = [R][L]/K_d$ into $[R] + [RL] = R_T$ gives $[R](1 + [L]/K_d) = R_T$, so $[R] = R_T K_d/(K_d + [L])$ and $[RL]/R_T = [L]/(K_d + [L]) = K[L]/(1 + K[L])$. Writing $\theta([L]) = 1 - K_d/(K_d + [L])$ yields $\theta(0) = 0$, strict monotonicity, and $\theta([L]) \to 1$ as $[L] \to \infty$. The equation $[L]/(K_d + [L]) = 1/2$ reduces to $2[L] = K_d + [L]$, i.e. $[L] = K_d$. Under the real-power convention $x^1 = x$ on $[0, \infty)$ (with $0^1 = 0$), $h([L]) = [L]^1/(K_d^1 + [L]^1) = [L]/(K_d + [L])$.

## Sources

- E. C. Hulme and M. A. Trevethick, "Ligand binding assays at equilibrium: validation and interpretation", *British Journal of Pharmacology* 161(6) (2010), 1219–1237, <https://doi.org/10.1111/j.1476-5381.2009.00604.x> (PMC3000649): section "Saturation binding studies", derivation from $[RL] = K[R][L]$ and $[R] + [RL] = [R_T]$, and Eqs. (1a)–(1b) (Langmuir isotherm).
- I. Jarmoskaite, I. AlSadhan, P. P. Vaidyanathan and D. Herschlag, "How to measure and evaluate binding affinities", *eLife* 9 (2020), e57264, <https://doi.org/10.7554/eLife.57264> (PMC7452723): section "Avoid the titration regime", Eqs. (4a)–(4b) (with the roles of the two binding partners swapped).
