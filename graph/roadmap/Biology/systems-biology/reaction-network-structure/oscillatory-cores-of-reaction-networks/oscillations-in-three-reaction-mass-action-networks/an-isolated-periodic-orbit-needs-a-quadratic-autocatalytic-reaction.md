# An isolated periodic orbit of a rank-two trimolecular quadratic network needs a reaction 2X → 3X

Throughout, a network has finitely many species and reactions, and its [mass-action system](../../mass-action-systems/mass-action/README.md) has positive rate constants and is considered on the closed nonnegative orthant; its solutions stay in their stoichiometric classes, the intersections of the orthant with the translates of the span of the columns of the [stoichiometric matrix](stoich-matrix.md), and a periodic orbit is a [nonconstant periodic solution in the nonnegative orthant](has-nonneg-periodic-orbit.md). The molecularity of a complex is the sum of its stoichiometric coefficients. A network is **quadratic** if every source complex has molecularity at most two, and **trimolecular** if additionally every target complex has molecularity at most three. A species is **trivial** if its row of the stoichiometric matrix is zero; species that occur in no complex are not counted as species of the network.

If a rank-two, trimolecular, quadratic mass-action network with no trivial species admits an isolated periodic orbit, it contains a reaction $2X_j \to 3X_j$ for some species $X_j$.

## Depends on

- [Stoich Matrix](stoich-matrix.md)
- [Values in the stoichiometric subspace](../../mass-action-systems/mass-action/mass-action-field-mem.md), for the stoichiometric classes
- [Has Nonneg Periodic Orbit](has-nonneg-periodic-orbit.md)

## Proof depends on

None.

## Expansion

This statement was split from the page on [Theorem 1](no-isolated-periodic-orbits-in-three-reaction-trimolecular-quadratic-networks.md) of the source as written there. It remains to compare it, with its hypotheses and conventions, with the cited place of the source; on the page it comes from, it is listed among the supporting results for three-reaction networks, and whether the source states it for every rank-two network or only for three reactions has not been checked.

## Sources

- M. Banaji, B. Boros, J. Hofbauer, "Oscillations in three-reaction quadratic mass-action systems", Studies in Applied Mathematics (2024), <https://doi.org/10.1111/sapm.12639> (PMC10953466), Corollary 1.
