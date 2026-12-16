# Biased voter process

**Biased voter process** on `ℤ² × ℤ_w` with selective advantage `β`, started from the
configuration `A`: a family `ξ t ω` of sets of type-1 sites, indexed by times `t ≥ 0` and
outcomes `ω` of a probability space `(Ω, P)` with a filtration `ℱ`, such that

* `ξ 0 ω = A` for every `ω`;
* `{ω : x ∈ ξ t ω}` is `ℱ t`-measurable for every `t` and every site `x`;
* for every `ω` and site `x`, the path `t ↦ (x ∈ ξ t ω)` is constant on `[t, t + ε)` for some
  `ε > 0`, for every `t`, and constant on `(t - ε, t)` for some `ε > 0`, for every `t > 0`;
* for every finite set of sites `F` and every `f` depending only on the types at `F`
  (`DependsOnSites`), the process
  `f(ξ t) - ∫₀ᵗ L f(ξ s) ds` is a martingale with respect to `ℱ` and `P`, where `L` is
  `generator w β F`.

## Sources

- Foo, Gunnarsson, Leder and Storey, arXiv:2007.03366v2, Section 2.
