# Is Lyapunov Like

`W` is a Lyapunov-like function for the reactions `f` and `g` (Wentz–Bortz, Definition 2.2,
properties (P1)–(P5)). `W` is a real-valued map on `ℝ × ℝ`; `∂ᵤW` and `∂ᵥW` are `partialU W`
and `partialV W`, the second derivatives `∂ᵤᵤW`, `∂ᵥᵥW` are taken the same way, and `∂ᵤᵥW` is
`partialUV W`, all within the nonnegative coordinate half-lines (right derivatives at zero).
The conditions are:

* `W` is `C²` and nonnegative on the closed nonnegative quadrant;
* (P1) there is `K > 0` with `∂ᵤW(u, v) f(u, v) + ∂ᵥW(u, v) g(u, v) ≤ 0` for all `u, v ≥ 0`
  with `u + v ≥ K`;
* (P2) `∂ᵤᵤW > 0`, `∂ᵥᵥW > 0` and `∂ᵤᵥW ≥ 0` at every point of the quadrant;
* (P3) for every `M` there is `R ≥ 0` with `M ≤ W(u, v)` for all `u, v ≥ 0` with `u + v ≥ R`;
* (P4) there are `u₀, v₀ ≥ 0` such that `∂ᵤW(u, v) > 0` for `u ≥ u₀`, `v ≥ 0`,
  `∂ᵥW(u, v) > 0` for `u ≥ 0`, `v ≥ v₀`, `|∂ᵤW(u, v) / ∂ᵥW(u, v)|` is bounded over `v ≥ v₀`
  for each `u ≥ 0`, and `|∂ᵥW(u, v) / ∂ᵤW(u, v)|` is bounded over `u ≥ u₀` for each `v ≥ 0`;
* (P5) for each `v ≥ 0`, either `∂ᵤW(u, v) → ∞` as `u → ∞`, or both `∂ᵤW(u, v)` and
  `∂ᵤᵥW(u, v)` have finite limits as `u → ∞`; and for each `u ≥ 0`, either `∂ᵥW(u, v) → ∞`
  as `v → ∞`, or both `∂ᵥW(u, v)` and `∂ᵤᵥW(u, v)` have finite limits as `v → ∞`.

## Sources

- Wentz–Bortz, arXiv:1903.09680, Section 2.
