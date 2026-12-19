# Private ERM and DP-SCO setup

Let `W` be a nonempty closed convex set in `d`-dimensional
Euclidean space with `dist u v ≤ D` for all `u, v ∈ W`, and let every loss `w ↦ loss w z` be
`L`-Lipschitz on `W`. For a dataset `S` of `n ≥ 1` points, the empirical risk is the
mean `F̂_S(w) = (1/n) ∑ᵢ loss w (S i)`; for a probability measure `ν` on the data points, the
population risk is `F(w) = ∫ loss w z dν(z)`. Population finiteness is expressed by integrability
at one feasible point and measurable losses at every feasible point; Lipschitzness propagates
integrability. Then `W` is compact, both risks are continuous on `W`, the empirical and population
minima over `W` are attained, and every point of the space has a unique nearest point in `W`
(Euclidean projection is unique).

The results here require neither convexity of the losses nor differential privacy of
the mechanism. A private optimization mechanism is a Markov kernel `A` from datasets to `W` that is
`(ε, δ)`-differentially private, with `ε ≥ 0` and `δ ∈ [0, ∞]`: for every two datasets `S, S'`
that are equal or differ in one entry (replacement neighbours) and every measurable set `O` of
outputs, `P(A(S) ∈ O) ≤ exp ε · P(A(S') ∈ O) + δ`. Its expected excess empirical risk on a fixed
dataset `S` is `E_{w∼A(S)}[F̂_S(w)] − min_{v∈W} F̂_S(v)`, and its expected excess population risk
is `E_{S∼νⁿ} E_{w∼A(S)}[F(w)] − min_{v∈W} F(v)`, using both sources of randomness. The
randomized expectations of both risks are integrable, and each minimum is the value of the risk
at an attained minimizer.

For derivative-based algorithms, a fixed rule `g w z`, independent of the remaining dataset,
must give gradients or subgradients with norm at most `L` at every feasible `w`. The norm bound
is explicit also in the gradient case: Lipschitzness on a constrained set alone does not bound an
ambient gradient. At every feasible `w`, the sums `∑ᵢ g w (S i)` over two replacement neighbours
differ in norm by at most `2 * L`. This is a sensitivity bound at one fixed parameter, not by
itself a privacy guarantee for an optimizer.

Compactness, continuity, attained minima, the unique projection, the integrability claims and the
`2 * L` bound are derived here; the Markov-kernel encoding, equal datasets counting as
neighbours, and the explicit gradient-norm bound are this formalization's conventions.

## Sources

- R. Bassily, A. Smith and A. Thakurta, "Differentially Private Empirical Risk Minimization: Efficient Algorithms and Tight Error Bounds", FOCS (2014) (not read; unverified); arXiv:1405.7085v2, Section 1, the problem formulation paragraph (a closed convex set and convex `L`-Lipschitz losses; there the empirical loss is the sum `∑ᵢ ℓ(θ; dᵢ)`, not the mean, so its excess empirical risk is `n` times the one above), equation (1) (expected excess empirical risk over the algorithm's coins) and the differential privacy paragraph (neighbours differ in one entry); R. Bassily, V. Feldman, K. Talwar and A. Thakurta, "Private Stochastic Convex Optimization with Optimal Rates", NeurIPS (2019) (not read; unverified); arXiv:1908.09970v1, Section 2, the notation paragraph (a convex compact parameter set), the definitions of the empirical loss as the mean `(1/n) ∑ᵢ ℓ(w, zᵢ)` and of the population loss, the stochastic convex optimization paragraph (expected excess population loss over `S ∼ Dⁿ` and the algorithm's randomness) and the differential privacy paragraph (datasets differing in exactly one data point).
