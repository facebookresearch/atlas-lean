# Evolutionarily stable responses in the premature-vaccine game

Let the rates satisfy `λ > 0`, `r, d ≥ 0`, `b > d` and `ν > 0`, and the costs `c_{v_1} ≥ 0` and
`c_{v_2}, c̄_{v_2} > 0`. Let `s` be a continuous shape with `s(θ, 0) = 0` for every `θ`, and let
the policy `π(β)` of its family have the response `q = min {β s, 1}` (`response s β`), whose
untruncated value is `q̃ = β s`; whatever `s`, `π(0)` is the non-vaccinating response `q = 0`.
Write `ρ = λ / (r + b + d_e)`, `μ = b / ν`, `p_I(θ) = λ θ / (λ θ + ν)`, `h` for the vaccination
incentive `h(θ, ψ) = c_{v_1} + min {c̄_{v_2}, c_{v_2} / ψ} - p_I(θ) (c_{I_1} + c_{I_2} d_e θ)` of
`utility` (with `c_{v_2} / 0` read as `∞`), `h_m = h(1 - 1 / ρ, 0)` and
`(θ_E, ψ_E) = (1 - 1 / ρ - 1 / (μ ρ), 1 / (μ ρ))`. Without excess deaths, `d_e = 0`:

1. `ρ = λ / (r + b)` and `h_m = c_{v_1} + c̄_{v_2} - p_I(1 - 1 / ρ) c_{I_1}`.
2. If `ρ < 1`, or `ρ > 1` and `h_m > 0`, then `π(0)` is an ESS-AS (`IsESSAS`) at some state.
3. If `ρ > 1` and `h_m < 0`, some policy `π(β)` with `β ≥ 0` is an ESS-AS at some state if and
   only if, for some `β* > 0`, `π(β*)` has an attractor (`IsAttractor`) whose infected and
   vaccinated fractions are `(θ_E, ψ_E)`, where `q = 1` but `q̃ = β* s(θ_E, ψ_E) ≠ 1`, and
   `μ ρ > μ + 1` and `h(θ_E, ψ_E) < 0`.
4. If `ρ > 1` and `h_m < 0`, every ESS-AS of a policy `π(β)` with `β ≥ 0` has `q = 1` at its
   state, whose infected and vaccinated fractions are `(θ_E, ψ_E)`, and `θ_E > 0`: everyone who
   reaches the facility vaccinates, and no ESS-AS eradicates the disease.
5. If `μ ρ < μ + 1` and `β s(0, 1 / (1 + μ)) > 1`, then `π(β)` has an attractor whose infected
   and vaccinated fractions are `(0, 1 / (1 + μ))`, at which the disease is eradicated. For the
   follow-the-crowd shape `s = ψ` the condition is `β > μ + 1`, which is `q̃(0, 1 - μ / β) > 1`,
   and implies `β > μ ρ`; for the free-riding shape `s = ψ (1 - ψ)` it is
   `β > (μ + 1)² / μ`, which is `q̃(0, 1 - √(μ / β)) > 1`, and implies `β > ρ² μ`.

The definitions of `IsAttractor` and `IsESSAS` coincide with the source's attractors and its
Definition 1 where its Appendix C, Lemma 6 (p. 26) applies (`ρ > 1` and `q̃ ≠ 1` at the attractor),
and for `β = 0` with `ρ < 1`, which the proof of its Lemma 1 (Appendix C) covers by arguing as in
Lemma 6: there the attractor of the population with mutants near a given attractor is unique, and
since a unique best response is `0` with `h > 0` or `1` with `h < 0`, the condition on mutants
follows from the first one by continuity of `h`; in the cases of items 2–4 the response is
constant near the attractor, where these facts hold by computation. The positive attractors are
exponentially stable in a full neighbourhood (Lyapunov's indirect method), so their restriction to
the solutions that start in the state region costs nothing.

## Sources

- V. Singh, K. Agarwal, Shubham and V. Kavitha, "Evolutionary vaccination games with premature vaccines to combat ongoing deadly pandemic", arXiv:2109.06008v1 (2021), Section 5: Eq. (12) (the formula for `h_m` in item 1), Lemma 1 (item 2), Theorem 5 (item 3) and its proof (item 4: an ESS-AS has `q* = 1` and the attractor `(θ_E, ψ_E)`, and `θ_E > 0` iff `μ ρ > μ + 1`), for the families `F_C`, `F_R` and `V_{FC}^1` of its Section 2 (`s = ψ`, `ψ (1 - ψ)` and `θ ψ`), with proofs that rest on the attractors of Section 4 (Theorems 2–4, Tables 1–3) and on Appendix C, Lemma 6 (p. 26); Section 4, Theorem 2 with Table 1 and Theorem 3 with Table 2 (item 5 for `s = ψ` and `s = ψ (1 - ψ)` and `ρ > 1`: the attractor `(0, 1 / (μ + 1))` when `μ ρ < μ + 1`). The source assumes `λ > 0` and `b > d + d_e` (Section 2); the other sign conditions are implicit in its rates and costs. Not stated in the cited source: items 2–5 for other shapes and item 5 for `ρ ≤ 1`. Standard; not stated in the cited source: the formula for `ρ` in item 1. The source's Section 5 also gives the zero of the `θ`-equation with excess deaths (`endemic_susceptible_eq`).
