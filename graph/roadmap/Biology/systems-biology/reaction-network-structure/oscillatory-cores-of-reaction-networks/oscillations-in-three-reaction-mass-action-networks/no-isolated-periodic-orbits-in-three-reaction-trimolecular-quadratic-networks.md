# No isolated periodic orbits in three-reaction trimolecular quadratic networks

**Setting.** A mass-action network is **quadratic** if every source complex has molecularity at most
two, and **trimolecular** if additionally every target complex has molecularity at most three. Three
reactions is the minimum number for oscillation, and a three-reaction system with a periodic orbit
must have rank two.

**Theorem 1.** Three-reaction, trimolecular, quadratic mass-action systems admit no isolated periodic
orbit, regardless of the number of species. Whenever such a system has a periodic orbit, all nearby
orbits are periodic as well.

**Theorem 4 (characterization).** If a three-reaction, quadratic, trimolecular mass-action system with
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

Including networks with trivial species, there are exactly 16 three-reaction, quadratic, trimolecular
networks, counted up to renaming of species, whose mass-action system has a periodic orbit for some
rate constants (Figure 1): the four networks of the family (21), eight obtained from these by adding
one trivial species, two obtained by adding two trivial species, the Ivanova reactions and the lifted
LVA.

Supporting results:

- **Lemma 2.** A rank-two mass-action system whose source complexes lie on a line admits no periodic
  orbit.
- **Corollary 1.** If a rank-two, trimolecular, quadratic mass-action network with no trivial species
  admits an isolated periodic orbit, it contains a reaction $2X_j \to 3X_j$ for some species $X_j$.
- **Theorem 2.** Three-reaction, two-species, trimolecular, quadratic mass-action systems admit no
  isolated periodic orbit.
- **Lemma 6.** A quadratic mass-action system with three species, three reactions and rank two, with
  no trivial species, that contains a reaction $2X \to 3X$ and has a periodic orbit for some rate
  constants belongs to the lifted LVA family (24).
- **Lemma 7.** If a quadratic mass-action network with four species, three reactions and rank two, with
  no trivial species, contains a reaction $2X \to 3X$ and has a positive equilibrium, then up to
  renaming of species it is the network (27): $2X \to 3X$, $X + Y \to Z + W$, $Z + W \to Y$. For every
  choice of rate constants this system has exactly one positive equilibrium in every positive
  stoichiometric class, that equilibrium is a saddle, and so the system has no periodic orbit.
- **Lemma 8.** For five or more species, a three-reaction, rank-two network with no trivial species that
  contains a reaction $2X \to 3X$ is dynamically trivial, so its mass-action system has no periodic
  orbit.

Hence a three-reaction quadratic system with an isolated periodic orbit needs a target complex of
molecularity at least four. **Theorem 3** classifies the planar three-reaction quadratic systems with
an Andronov–Hopf bifurcation: exactly two families admit a supercritical bifurcation (hence a stable
limit cycle), with source complexes $\{2X, X+Y, Y\}$ and $\{2X, X+Y, 0\}$; exactly four of the networks with an
Andronov–Hopf bifurcation are tetramolecular (all supercritical, in the first family), every other one
has a target complex of molecularity at least five, and every network of the second family has a target
complex of molecularity at least seven.

## Depends on

- [Vertical Andronov–Hopf bifurcation in the lifted Lotka–Volterra–Autocatalator](vertical-andronov-hopf-bifurcation-in-the-lifted-lotka-volterra-autocatalator.md)

## Proof depends on

- [Orientation formula for the Jacobian determinant of three-reaction networks](orientation-formula-for-the-jacobian-determinant-of-three-reaction-networks.md)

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

## Sources

- M. Banaji, B. Boros, J. Hofbauer, "Oscillations in three-reaction quadratic mass-action systems", Studies in Applied Mathematics (2024), <https://doi.org/10.1111/sapm.12639> (PMC10953466). Theorem 1, Lemma 2, Lemma 3, Corollary 1, Lemma 4, Theorem 2, Theorem 3, Theorem 4, Lemmas 6–8, Equations (2), (3), (11), (21), (24) and (27), Figure 1, Introduction.
