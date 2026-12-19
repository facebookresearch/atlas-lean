# Banaji–Boros Classification of Smallest Bimolecular Hopf Networks

A bimolecular mass-action network admitting Andronov–Hopf bifurcation needs at least three species and four irreversible reactions; up to natural equivalence exactly 86 such minimal networks admit nondegenerate Hopf bifurcation, and 25 of them admit both supercritical and subcritical bifurcations.

A reaction network is bimolecular if every reactant and product complex $y$ satisfies $\sum_i y_i\le 2$. A reversible reaction counts as two irreversible reactions. With mass-action kinetics and the rate constants as parameters, a nondegenerate Andronov–Hopf bifurcation is one at a positive equilibrium where, relative to the stoichiometric compatibility class, the Jacobian has a simple pair of purely imaginary eigenvalues and no other eigenvalue on the imaginary axis, the pair crosses the axis with nonzero speed along a parameter path, and the first Lyapunov coefficient is nonzero; its sign distinguishes supercritical from subcritical bifurcations. A nondegenerate Bautin bifurcation is a codimension-two point where the first Lyapunov coefficient vanishes and the second is nonzero, with the usual transversality conditions.

**Theorem.** (a) Every bimolecular mass-action network that admits an Andronov–Hopf bifurcation has at least three species and at least four irreversible reactions. (b) Among bimolecular networks with exactly three species and exactly four irreversible reactions there are, up to the natural equivalence used in the source, exactly 86 networks that admit a nondegenerate Andronov–Hopf bifurcation. (c) Exactly 25 of these 86 networks admit both supercritical and subcritical Andronov–Hopf bifurcations, and each of these 25 admits a nondegenerate Bautin bifurcation. (d) Exactly 31 of the 86 networks admit more than one nondegenerate periodic orbit, and 29 admit the coexistence of a stable equilibrium with a stable periodic orbit.

## Context

The classification identifies the minimal chemical oscillators among bimolecular mass-action networks, extending an isolated example of Wilhelm to a complete list; combined with inheritance theorems, it predicts oscillation in larger networks that contain one of these networks in a suitable sense.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (a) follows because bimolecular networks with at most two species cannot produce the required nondegenerate pair of imaginary eigenvalues together with a nonzero first Lyapunov coefficient, and with at most three reactions the stoichiometric rank and the Jacobian structure are too restricted. Parts (b) to (d) are computer-assisted: one enumerates all three-species, four-reaction bimolecular networks up to equivalence, discards those of rank below two or without positive equilibria, parametrizes positive equilibria, and uses the Routh–Hurwitz conditions to locate Hopf points. The first and second Lyapunov coefficients are then computed symbolically to decide the criticality and the Bautin points, and further bifurcation analysis counts periodic orbits. Needed sub-lemmas: the Hopf and Bautin bifurcation theorems relative to an invariant affine class, the Hurwitz characterization of a simple imaginary pair, formulas for Lyapunov coefficients, and a certified enumeration of the network equivalence classes.

## Sources

- M. Banaji and B. Boros, The smallest bimolecular mass action reaction networks admitting Andronov–Hopf bifurcation, Nonlinearity 36 (2023) 1398–1433, [doi:10.1088/1361-6544/acb0a8](https://doi.org/10.1088/1361-6544/acb0a8)
