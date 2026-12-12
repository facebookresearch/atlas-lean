# Lyapunov function for the normalized SIRS model with disease mortality

Let the birth rate
`θ` be nonnegative, `0 < δ < γ`, `δ < ω` and `σ < 𝓑`, where `σ = g + γ + ζ + δ`, `ω = g + ψ + ζ`
and `g = θ - ζ`, for any real natural death rate `ζ` and waning-immunity rate `ψ`. Write
`Î = endemicI P 𝓑 = (b - √Δ) / (2 δ (𝓑 - δ))` and
`R̂ = endemicR P 𝓑 = (1 - σ / 𝓑) - (1 - δ / 𝓑) Î`, with `b = γ 𝓑 + ω (𝓑 - δ) + δ (𝓑 - σ)` and
`Δ = b² - 4 δ ω (𝓑 - δ) (𝓑 - σ)` (`discriminant P 𝓑`); `a = 𝓑 / (γ + δ R̂)` (`lyapunovWeight P 𝓑`);
`V = lyapunov P 𝓑`, so `V(I, R) = (I - Î) + Î log (Î / I) + (a / 2) (R - R̂)²`; and
`W(I, R) = -(𝓑 - δ) (I - Î)² - a (ω - δ I) (R - R̂)²`. A solution is a pair `(I, R)` with
`IsSolution P 𝓑 I R`: the model's equations at every `t ≥ 0`, with derivatives within `[0, ∞)`.
Then:

1. `Δ > 0`; `(Î, R̂)` lies in `(0, 1] × [0, 1]` and solves `𝓑 - σ = 𝓑 (I + R) - δ I` and
   `0 = γ I - ω R + δ R I`; it is the only solution of these two equations in `(0, 1] × [0, 1]`;
   and `Î + R̂ ≤ 1`.
2. For the transmission rate `β* = 𝓑`, with endemic equilibrium `(Î, R̂)`: along every solution,
   at every time `t ≥ 0` with `I t > 0`, the function `τ ↦ V(I τ, R τ)` has derivative
   `W(I t, R t)` within `[0, ∞)` (a right derivative at `t = 0`).
3. For every `(I, R) ∈ (0, 1] × [0, 1]`, `W(I, R) ≤ 0`, with equality only at `(Î, R̂)`.
4. From every initial state in `(0, 1] × [0, 1]` there is a solution.
5. `(Î, R̂)` is Lyapunov stable: for every `ε > 0` there is `η > 0` such that every solution whose
   initial state lies within distance `η` of `(Î, R̂)` stays within distance `ε` of it at every
   time `t ≥ 0` (the sup distance on `ℝ × ℝ`).
6. Every solution whose initial state lies in `(0, 1] × [0, 1]` converges to `(Î, R̂)`.

Items 5 and 6 make `(Î, R̂)` globally asymptotically stable on `(0, 1] × [0, 1]`.

## Sources

- J. Certório, N. C. Martins and R. J. La, *Epidemic population games with nonnegligible disease death rate*, IEEE Control Systems Letters 6 (2022), 3229–3234; arXiv:2204.00953. The model (7) and Assumption 3 (`δ > 0`, `δ < ω`, `δ < γ`, `σ < β⃗₁`) are in Section III.A, where `θ` is a birth rate. Item 1 is Remark 3 with the equations (14) and the formulas (15) of Section III.D, stated there for `𝓑` in `[β⃗₁, β⃗ₙ]`, and proved in the Appendix, which uses `σ = σ̄ + g > δ` and whose (29) bounds `Δ` below by `(γ 𝓑)² + 2 γ 𝓑 (ω (𝓑 - δ) + δ (𝓑 - σ))`, so that `Î` is real. Items 2 and 3 are (10)–(13) of Section III.C, which concludes from them that `V` is a Lyapunov function on `(0, 1] × [0, 1]`, to establish the asymptotic stability of `(I*, R*)`. Item 4 and the proofs of items 5 and 6 (Lyapunov's direct method on the forward-invariant set `(0, 1] × [0, ∞)`) are standard; not stated in the cited source.
