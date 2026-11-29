# Hardy's nonlocality without inequalities

**Theorem.** No local hidden-variable model satisfies Hardy's three zero-probability conditions together with a positive probability for the fourth joint outcome. Quantum mechanics does, and the largest such probability over all quantum strategies is $(5\sqrt 5 - 11)/2 \approx 0.09$, attained with two qubits.

Setting. Alice chooses a measurement $A_0$ or $A_1$ and Bob $B_0$ or $B_1$, each with outcomes in $\{0, 1\}$; $P(a, b \mid A_x, B_y)$ denotes the joint outcome probabilities. Hardy's conditions with parameter $q$ are

$$
P(1, 1 \mid A_0, B_0) = q, \quad P(1, 0 \mid A_0, B_1) = 0, \quad P(0, 1 \mid A_1, B_0) = 0, \quad P(1, 1 \mid A_1, B_1) = 0 .
$$

1. In every local hidden-variable model (correlations of the form $\int p(a \mid x, \lambda)\, p(b \mid y, \lambda)\, d\mu(\lambda)$) satisfying the last three conditions, $q = 0$.
2. For every quantum model (any Hilbert spaces, any state of the composite system, any measurements on the two factors) satisfying the last three conditions, $q \le (5\sqrt 5 - 11)/2$.
3. Equality in part 2 is attained by a pure two-qubit state with projective measurements.
4. Every pure entangled two-qubit state that is not maximally entangled admits projective measurements with $q > 0$; a maximally entangled two-qubit state admits none.

## Depends on

- [Two-player nonlocal games: classical and entangled values](../two-player-nonlocal-games-classical-and-entangled-values.md)

## Proof depends on

None.

## Expansion

This node is to be broken down into: part 1 for deterministic and then mixed local models, using the deterministic and tensor-product strategies of [two-player nonlocal games](../two-player-nonlocal-games-classical-and-entangled-values.md); an explicit two-qubit state and pair of measurement bases attaining $q = (5\sqrt 5 - 11)/2$; the two-qubit optimization showing no larger $q$ for qubits, with part 4; and the dimension-free bound of part 2, whose standard proof route needs a page for Jordan's lemma reducing two binary projective measurements per party to qubit blocks, plus Naimark dilation for general measurements.

Part 1 reduces to deterministic hidden variables, which are extreme points of the local set. For one with $a_0 = b_0 = 1$, the second condition forces $b_1 = 1$, the third forces $a_1 = 1$, and then the fourth fails; so this outcome has probability zero. Part 4 and the two-qubit value are Hardy's; the bound for arbitrary dimensions in part 2 is the device-independent result of Rabelo, Zhi and Scarani. The value $(5\sqrt 5 - 11)/2 = 0.0901\ldots$ is about nine percent. The contradiction comes from outcomes assigned probability zero together with one positive probability, not from a violated average, which is why the argument is called nonlocality without inequalities. The CHSH inequality and Tsirelson's bound give the statistical form of the same phenomenon.

## Sources

- L. Hardy, "Quantum mechanics, local realistic theories, and Lorentz-invariant realistic theories", Physical Review Letters 68 (1992), 2981–2984. https://doi.org/10.1103/PhysRevLett.68.2981
- L. Hardy, "Nonlocality for two particles without inequalities for almost all entangled states", Physical Review Letters 71 (1993), 1665–1668. https://doi.org/10.1103/PhysRevLett.71.1665
- R. Rabelo, L. Y. Zhi and V. Scarani, "Device-independent bounds for Hardy's experiment", Physical Review Letters 109 (2012), 180401. https://doi.org/10.1103/PhysRevLett.109.180401
