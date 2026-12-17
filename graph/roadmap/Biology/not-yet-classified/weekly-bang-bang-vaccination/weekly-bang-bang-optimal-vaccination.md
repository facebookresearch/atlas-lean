# Weekly bang-bang structure of optimal vaccination with linear costs and supply constraints

**Weekly bang-bang structure of optimal vaccination with linear costs and supply
constraints** (Moschen and Aronna). For the metapopulation vaccination model `M` with
admissible data, susceptible initial fractions `s₀ > 0` and nonnegative initial stages `x₀`:

1. (Proposition 1) Every admissible control has exactly one trajectory on `[0, T]` from the
   given initial state; it stays in the nonnegative orthant, and its susceptible fractions are
   bounded below by positive constants `lᵢ`.
2. (Proposition 2) If the susceptible fractions of the admissible processes have a common
   positive lower bound, as the proof of Proposition 2 uses at (4), then the problem (7) has a
   global minimiser.
3. (Proposition 3) If `Dε > 0` on `[0, T]`, as the proof of Proposition 3 uses, then every
   Pontryagin multiplier of an optimal process is normal: `λ₀ > 0`.
4. (Lemma 1, Theorems 1 and 2) Assume in addition the source's Assumption 1: `fⱼ`, `f₀` and `g`
   are linear with `βᵢⱼ ≥ 0`, `∇f₀ ≥ 0` and `Dg` Metzler, and vaccination reaches a
   cost-bearing stage. Let `(s, x, V, u)` be an optimal process with `fᵢ(x(t)) > 0`, and let
   `(ψˢ, ψˣ, ψⱽ, λ, r, r')` be a normalized multiplier of it (`λ₀ = 1`). Then:
   * (Lemma 1, shadow prices) `ψ₁^{x⁽ⁱ⁾}(t) < ψᵢˢ(t) < 0`, `ψ̇ᵢˢ(t) > 0` and
     `ψ̇₁^{x⁽ⁱ⁾}(t) ≥ 0` for every `t ∈ [0, T)`: a newly infected individual costs more than a
     susceptible one, and both shadow prices relax towards zero.
   * (Theorem 1, no singular arcs) On a week window `W_{w,ε}` there is no open interval on
     which `0 < uᵢ s⁽ⁱ⁾ < vᵢᵐᵃˣ` almost everywhere, so each group is vaccinated either at full
     capacity or not at all.
   * (Theorem 2, one switch per week) On each week window there is a switching time `τ` with
     `uᵢ s⁽ⁱ⁾ = vᵢᵐᵃˣ` almost everywhere before `τ` and `uᵢ = 0` almost everywhere from `τ` on,
     and `τ` is at or before every time of the window at which the stock is exhausted
     (`V = Dε`). So vaccination that happens during a week started at the beginning of the
     week, once it stops it stays off for the rest of the week, and it stops as soon as the
     stock is exhausted.

The source states Propositions 2 and 3 without these hypotheses; its proofs use them.

## Sources

- L. M. Moschen and M. S. Aronna, *Bang-Bang Optimal Control of Vaccination in Metapopulation Epidemics with Linear Cost Structures*, arXiv:2503.15154v4 (2025), Propositions 1-3, Lemma 1, Theorem 1 and Theorem 2; published as IEEE Control Systems Letters 9 (2025), 492-497, <https://doi.org/10.1109/lcsys.2025.3575227>.
