# Regular Path

A regular path in `B`: an open interval `I` of times, a position `q`, continuous on `I`,
and a velocity `v` with `q t ∈ closure B`, `‖v t‖ = 1` and `q t ∉ singularPoints B` for
`t ∈ I`, such that:

- for `a < b` in `I` with `q t ∈ B` on `(a, b)`: `q b = q a + (b - a) v a`, and
  `q t = q a + (t - a) v a` and `v t = v a` for `t ∈ [a, b)`;
- at each `t ∈ I` with `q t ∈ ∂B` there are `δ > 0`, unit vectors `v⁻` and `v⁺`, and an inward
  unit normal `n` at `q t` with `v⁺ = v⁻ - 2 ⟨v⁻, n⟩ n`, `∠(-v⁻, n) = ∠(v⁺, n)` and `v t = v⁺`;
  on `I ∩ (t - δ, t)` the motion is `q s = q t + (s - t) v⁻` inside `B` with velocity `v⁻`, and on
  `I ∩ (t, t + δ)` it is `q s = q t + (s - t) v⁺` inside `B` with velocity `v⁺`.
