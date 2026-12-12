# Tumor–estrogen–fat model: well-posedness and bounds

Let `p` be parameters of the model
(`k₁, a₁, m₁, r, μ, α`, all positive) and let the initial values `T₀, E₀, F₀` be non-negative.
Then:

* the model has a solution `(T, E, F)` (`IsSolution p T E F`) with `T(0) = T₀`, `E(0) = E₀` and
  `F(0) = F₀`, and any two such solutions agree on `[0, ∞)`;
* every such solution satisfies `T(t) ≥ 0`, `E(t) ≥ 0`, `F(t) ≥ 0`, `F(t) ≤ F₀` and
  `T(t) ≤ max(T₀, 1/m₁)` for all `t ≥ 0`, is bounded on `[0, ∞)`, and has
  `limsup_{t→∞} E(t) ≤ r F₀ / μ`;
* at every `t ≥ 0` with `T(t) > 1/m₁`, the derivative of `T` within `[0, ∞)` exceeds
  `k₁ T(t) (1 - m₁ T(t))`;
* if `T₀ > 1/m₁`, then `T(t)` converges to a limit `L > 1/m₁` as `t → ∞`, and
  `limsup_{t→∞} T(t) > 1/m₁`.

The upper limits are `Filter.limsup` along `Filter.atTop`.

## Sources

- T. Akman, L. M. Arendt, J. Geisler, V. N. Kristensen, A. Frigessi and A. Köhn-Luque, arXiv:2301.10553, Section 2.3: Proposition 1 (existence, uniqueness, non-negativity and boundedness of the solution for non-negative initial values) and its proof (`F(t) ≤ F₀`, and `limsup E ≤ r F₀ / μ`, (2.7)–(2.8)). The bound `T(t) ≤ max(T₀, 1/m₁)`, the failure of that proof's inequality (2.5), `T' ≤ k₁ T (1 - m₁ T)`, where `T > 1/m₁`, and the convergence of `T` to a limit above `1/m₁` when `T₀ > 1/m₁`, against the reading `limsup T ≤ 1/m₁` of its (2.6), are not stated in the source; they follow by standard comparison and integrating-factor arguments.
