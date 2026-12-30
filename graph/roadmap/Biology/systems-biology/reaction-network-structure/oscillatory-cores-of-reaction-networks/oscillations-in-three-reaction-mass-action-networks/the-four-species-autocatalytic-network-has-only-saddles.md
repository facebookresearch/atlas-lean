# Positive equilibria of four-species quadratic networks with a reaction 2X → 3X

Throughout, a network has finitely many species and reactions, and its [mass-action system](../../mass-action-systems/mass-action/README.md) has positive rate constants and is considered on the closed nonnegative orthant; its solutions stay in their stoichiometric classes, the intersections of the orthant with the translates of the span of the columns of the [stoichiometric matrix](stoich-matrix.md), and a periodic orbit is a [nonconstant periodic solution in the nonnegative orthant](has-nonneg-periodic-orbit.md). The molecularity of a complex is the sum of its stoichiometric coefficients. A network is **quadratic** if every source complex has molecularity at most two, and **trimolecular** if additionally every target complex has molecularity at most three. A species is **trivial** if its row of the stoichiometric matrix is zero; species that occur in no complex are not counted as species of the network.

If a quadratic mass-action network with four species, three reactions and rank two, with no trivial species, contains a reaction $2X \to 3X$ and has a positive equilibrium, then up to renaming of species it is the network (27): $2X \to 3X$, $X + Y \to Z + W$, $Z + W \to Y$. For every choice of rate constants this system has exactly one positive equilibrium in every positive stoichiometric class, that equilibrium is a saddle, and so the system has no periodic orbit.

## Depends on

- [Stoich Matrix](stoich-matrix.md)
- [Values in the stoichiometric subspace](../../mass-action-systems/mass-action/mass-action-field-mem.md), for the stoichiometric classes
- [Has Nonneg Periodic Orbit](has-nonneg-periodic-orbit.md)

## Proof depends on

- [Saddles rule out periodic orbits in rank-two mass-action networks](rank-two-saddles-no-nonneg-periodic-orbi.md), for the last conclusion

## Expansion

This statement was split from the page on [Theorem 1](no-isolated-periodic-orbits-in-three-reaction-trimolecular-quadratic-networks.md) of the source as written there. It remains to compare it, with its hypotheses and conventions, with the cited place of the source.

## Sources

- M. Banaji, B. Boros, J. Hofbauer, "Oscillations in three-reaction quadratic mass-action systems", Studies in Applied Mathematics (2024), <https://doi.org/10.1111/sapm.12639> (PMC10953466), Lemma 7 and Equation (27).
