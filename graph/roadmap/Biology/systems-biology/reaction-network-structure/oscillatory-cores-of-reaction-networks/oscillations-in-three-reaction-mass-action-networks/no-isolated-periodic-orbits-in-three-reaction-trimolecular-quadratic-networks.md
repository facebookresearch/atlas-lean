# No isolated periodic orbits in three-reaction trimolecular quadratic networks

**Setting.** A mass-action network is **quadratic** if every source complex has molecularity at most
two, and **trimolecular** if additionally every target complex has molecularity at most three. Three
reactions is the minimum number for oscillation, and a three-reaction system with a periodic orbit
must have rank two.

**Theorem 1.** Three-reaction, trimolecular, quadratic mass-action systems admit no isolated periodic
orbit, regardless of the number of species. Whenever such a system has a periodic orbit, all nearby
orbits are periodic as well.

Hence a three-reaction quadratic system with an isolated periodic orbit needs a target complex of
molecularity at least four.

## Depends on

- [Vertical Andronov–Hopf bifurcation in the lifted Lotka–Volterra–Autocatalator](vertical-andronov-hopf-bifurcation-in-the-lifted-lotka-volterra-autocatalator.md)

## Proof depends on

- [Orientation formula for the Jacobian determinant of three-reaction networks](orientation-formula-for-the-jacobian-determinant-of-three-reaction-networks.md)
- [An isolated periodic orbit of a rank-two trimolecular quadratic network needs a reaction 2X → 3X](an-isolated-periodic-orbit-needs-a-quadratic-autocatalytic-reaction.md)
- [No isolated periodic orbits in three-reaction two-species trimolecular quadratic systems](no-isolated-periodic-orbits-for-two-species.md)
- [Periodic orbits of three-species quadratic networks with a reaction 2X → 3X](three-species-autocatalytic-networks-with-a-periodic-orbit-are-lifted-lva.md)
- [Positive equilibria of four-species quadratic networks with a reaction 2X → 3X](the-four-species-autocatalytic-network-has-only-saddles.md)
- [Quadratic networks with a reaction 2X → 3X and at least five species](five-or-more-species-autocatalytic-networks-are-dynamically-trivial.md)

## Expansion

Without a reaction $2X_j\to3X_j$, a divergence computation with a Dulac function (Bendixson–Dulac
test) shows that in quadratic trimolecular rank-two systems an isolated periodic orbit is impossible
(Lemma 3), and the three-reaction systems where periodic orbits occur at all are the Lotka and Ivanova
reactions and two related two-parameter families, all with centres (Lemma 4). With $2X\to3X$ present,
the planar case reduces via the orientation formula and the trace of the Jacobian to the generalized
LVA, whose positive equilibrium is a repellor with no periodic orbit; in higher dimension the species
count is controlled by Lemmas 6–8, leaving only the lifted LVA, whose periodic orbits form a
two-parameter family at a vertical Hopf point. Known oscillators such as the Selkov model (cubic
sources) or a four-reaction extension of the LVA show that the bounds on the number of reactions and
on molecularities cannot be dropped.

## Related results

- [Characterization of three-reaction trimolecular quadratic systems with a periodic orbit](characterization-of-three-reaction-trimolecular-quadratic-systems-with-a-periodic-orbit.md)
- [Sixteen three-reaction quadratic trimolecular networks with periodic orbits](sixteen-three-reaction-quadratic-trimolecular-networks-with-periodic-orbits.md)
- [Rank-two systems with collinear sources have no periodic orbit](rank-two-systems-with-collinear-sources-have-no-periodic-orbit.md)
- [Andronov–Hopf bifurcations in planar three-reaction quadratic systems](andronov-hopf-bifurcations-in-planar-three-reaction-quadratic-systems.md)

## Sources

- M. Banaji, B. Boros, J. Hofbauer, "Oscillations in three-reaction quadratic mass-action systems", Studies in Applied Mathematics (2024), <https://doi.org/10.1111/sapm.12639> (PMC10953466). Theorem 1, Lemma 3, Lemma 4, Introduction.
