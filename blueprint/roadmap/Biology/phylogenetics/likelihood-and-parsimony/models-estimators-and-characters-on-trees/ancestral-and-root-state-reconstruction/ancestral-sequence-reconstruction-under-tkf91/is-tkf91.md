# Is TKF91

Transition laws `P t x` of the TKF91 edge process, specified by three conditions: `P 0 x` is the
point mass at `x`; `P (s + t) x = (P s x).bind (P t)` for `s, t ≥ 0`; and for `t ≥ 0`, `u ↦ P u x y`
has derivative `generator ν lam μ π (fun z => (P t z y).toReal) x` at `t` within `[0, ∞)`.

## Sources

- Fan–Roch, Definition 1.
