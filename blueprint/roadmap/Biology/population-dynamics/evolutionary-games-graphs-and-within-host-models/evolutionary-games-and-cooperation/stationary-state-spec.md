# Public-goods diffusion on a weighted graph: stationary state and retention fractions

Let `V` be a finite set of vertices, let the weights `e : Matrix V V ℝ` be nonnegative and
symmetric, `e_ij = e_ji`, with `e_ii = 0` and `∑_j e_ij = 1` at every vertex, let the graph that
joins `i` and `j` when `e_ij > 0` be connected, and let `N` be the number of vertices. Suppose
that for any two vertices `i` and `j` some permutation `σ` of the vertices with
`e (σ a) (σ b) = e a b` for all `a` and `b` takes `i` to `j`. The source assumes bi-transitive
symmetry, which makes the weights symmetric and the graph vertex-transitive in this sense; the
theorem assumes these two consequences of it.

For every `λ > 0` (`lam`) and every state `s : V → ℝ`, with `ψ = stationaryState e λ s`:

* the rate of change of a state `x` vanishes at every vertex exactly when
  `(1 + λ) x_i = s_i + λ ∑_j e_ji x_j` for all `i`, and these equations hold exactly when `x = ψ`,
  so that they have exactly one solution, `ψ`;
* `ψ = ((1 + λ) I - λ eᵀ)⁻¹ s`, and `ψ` is the sum of the series `∑_n λⁿ (1 + λ)⁻ⁿ⁻¹ (eᵀ)ⁿ s`;
* `∑_i ψ_i = ∑_i s_i`, and if `0 ≤ s_i ≤ 1` for all `i`, as for the source's states with
  `s_i ∈ {0, 1}`, then `0 ≤ ψ_i ≤ 1` for all `i`;
* with decay at rate `d ≥ 0`, a state `x` satisfies `s_i - x_i - d x_i - λ x_i + λ ∑_j e_ji x_j = 0`
  for all `i` exactly when `x = (1 + d)⁻¹ stationaryState e (λ / (1 + d)) s`.

For `λ > 0` and a vertex `i`, let `ψ = stationaryState e λ (Pi.single i 1)` be the stationary
state of the state in which only `i` cooperates; the retention fractions of `i` are
`φ₀ = ψ_i` (`retentionSelf e λ i`) and `φ₁ = ∑_k e_ik ψ_k` (`retentionNeighbour e λ i`). For
every `λ > 0` and all vertices `i` and `j`, `(1 + λ) φ₀ = 1 + λ φ₁`, and `φ₀` and `φ₁` take the
same values at `j` as at `i`.

For every vertex `i`, as `λ → 0` from above, `φ₀ → 1`, `φ₁ → 0` and `stationaryState e λ s → s`
for every state `s`; as `λ → ∞`, `φ₀ → 1/N`, `φ₁ → 1/N`, and `stationaryState e λ s` tends to the
constant state `(∑_j s_j) / N` for every state `s`.

## Sources

- B. Allen, J. Gore and M. A. Nowak, "Spatial dilemmas of diffusible public goods", eLife 2 (2013), e01169: Eq. (1), Eq. (3) with the identity `(1 + λ) φ₀ = 1 + λ φ₁`, the definitions of `φ₀` and `φ₁`, the generating-function formula for `ψ`, and "Decay of the public good".
