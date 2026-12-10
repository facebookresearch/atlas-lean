# Existence of an optimal control

**Existence of an optimal control** (Parkinson and Roy, Theorem 3.1). Let `Ω ⊆ ℝ²` be a
bounded Lipschitz domain (`IsBoundedLipschitzDomain`), let `T > 0`, let the squared noise
intensities `σsq` be jointly twice continuously differentiable in `(x, w)` with `σⱼ²(x, w) ≥ c`
for some `c > 0`, every `x ∈ Ω`, every `w ∈ controlBox ub` and every `j`, let `ub i ≥ 0` for
every `i`, let the intervention cost `ℓ` be continuous and convex on `controlBox ub`, let the
penalties `K` and `G` be measurable with `|K| ≤ C_K` and `|G| ≤ C_G`, and let `f₀ ∈ L²(Ω)`. Then
there are an admissible control `U* ∈ admissibleControls T ub M` and a weak solution `f*` of the
Fokker–Planck system for `U*` (`IsStateSolution`) such that `J(f*, U*) ≤ J(g, U)` (`cost`) for
every `U ∈ admissibleControls T ub M` and every weak solution `g` of the Fokker–Planck system for
`U`.

## Sources

- C. Parkinson and S. Roy, "A Fokker-Planck framework for control of epidemics", arXiv:2601.20181, Section 3, Theorem 3.1, with the admissible controls (10) and the cost (12).
