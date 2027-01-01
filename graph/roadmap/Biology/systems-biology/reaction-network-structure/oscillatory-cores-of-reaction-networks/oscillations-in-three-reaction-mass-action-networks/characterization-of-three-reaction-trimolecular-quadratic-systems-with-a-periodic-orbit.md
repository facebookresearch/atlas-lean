# Characterization of three-reaction trimolecular quadratic systems with a periodic orbit

Throughout, a network has finitely many species and reactions, and its [mass-action system](../../mass-action-systems/mass-action/README.md) has positive rate constants and is considered on the closed nonnegative orthant; its solutions stay in their stoichiometric classes, the intersections of the orthant with the translates of the span of the columns of the [stoichiometric matrix](stoich-matrix.md), and a periodic orbit is a [nonconstant periodic solution in the nonnegative orthant](has-nonneg-periodic-orbit.md). The molecularity of a complex is the sum of its stoichiometric coefficients. A network is **quadratic** if every source complex has molecularity at most two, and **trimolecular** if additionally every target complex has molecularity at most three. A species is **trivial** if its row of the stoichiometric matrix is zero; species that occur in no complex are not counted as species of the network.

If a three-reaction, quadratic, trimolecular mass-action system with
no trivial species has a periodic orbit, then up to a permutation of the species its differential
equation is one of the following.

(I) The generalized Lotka equation (21), from the networks (11) $X \to (1+c)X$, $X + Y \to (1+d)Y$,
$Y \to 0$ with rate constants $\kappa_1, \kappa_2, \kappa_3 > 0$ and $c, d \in \{1, 2\}$:

$$\dot x = x(\kappa_1 c - \kappa_2 y), \qquad \dot y = y(\kappa_2 d x - \kappa_3).$$

Its unique positive equilibrium is a global center.

(II) The Ivanova equation (2), from $Z + X \to 2X$, $X + Y \to 2Y$, $Y + Z \to 2Z$ with rate constants
$\kappa_1, \kappa_2, \kappa_3 > 0$:

$$\dot x = x(\kappa_1 z - \kappa_2 y), \qquad \dot y = y(\kappa_2 x - \kappa_3 z), \qquad \dot z = z(\kappa_3 y - \kappa_1 x).$$

In each positive stoichiometric class $x + y + z = C > 0$ the unique positive equilibrium is a global
center.

(III) The lifted Lotka–Volterra–Autocatalator (LVA) equation (3), from $2X \to 3X$, $X + Y \to 2Y + Z$,
$Y + Z \to 0$ with rate constants $\kappa_1, \kappa_2, \kappa_3$ satisfying $\kappa_2 = \kappa_3 > \kappa_1 > 0$:

$$\dot x = x(\kappa_1 x - \kappa_2 y), \qquad \dot y = y(\kappa_2 x - \kappa_2 z), \qquad \dot z = y(\kappa_2 x - \kappa_2 z).$$

In each positive stoichiometric class $z - y = C > 0$ the unique positive equilibrium is a global
center, and there is no positive equilibrium in the positive classes with $C \le 0$.

## Depends on

- [Vertical Andronov–Hopf bifurcation in the lifted Lotka–Volterra–Autocatalator](vertical-andronov-hopf-bifurcation-in-the-lifted-lotka-volterra-autocatalator.md), for the lifted LVA
- [Stoich Matrix](stoich-matrix.md)
- [Values in the stoichiometric subspace](../../mass-action-systems/mass-action/mass-action-field-mem.md), for the stoichiometric classes
- [Has Nonneg Periodic Orbit](has-nonneg-periodic-orbit.md)

## Proof depends on

- [Vertical Andronov–Hopf bifurcation in the lifted Lotka–Volterra–Autocatalator](vertical-andronov-hopf-bifurcation-in-the-lifted-lotka-volterra-autocatalator.md), for the centres of the lifted LVA in case (III)

## Expansion

This statement was split from the page on [Theorem 1](no-isolated-periodic-orbits-in-three-reaction-trimolecular-quadratic-networks.md) of the source as written there. It remains to compare it, with its hypotheses and conventions, with the cited place of the source.

## Sources

- M. Banaji, B. Boros, J. Hofbauer, "Oscillations in three-reaction quadratic mass-action systems", Studies in Applied Mathematics (2024), <https://doi.org/10.1111/sapm.12639> (PMC10953466), Theorem 4, Equations (2), (3), (11) and (21).
