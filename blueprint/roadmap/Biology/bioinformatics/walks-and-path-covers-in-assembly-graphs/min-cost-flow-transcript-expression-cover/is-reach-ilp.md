# Reachability constraints for one walk

For a finite edge set `E`, nodes `s`, `t`,
traversal counts `x : V × V → ℕ`, node labels `d : V → ℕ` and selectors `y : V × V → ℕ`, write
`inflow v = ∑_{(u, v) ∈ E} x (u, v)` and `outflow v = ∑_{(v, w) ∈ E} x (v, w)`. The constraints
are: `outflow s ≤ 1`; `inflow v = outflow v` for `v ≠ s`, `v ≠ t`; `d s = 1`; `d v = 0` whenever
`v ≠ s` and `inflow v = 0`; `y e ≤ 1` for every `e`; `1 ≤ x e` whenever `e ∈ E` and `y e = 1`;
and, for every `v ≠ s` with `1 ≤ inflow v`, `∑_{(u, v) ∈ E} y (u, v) = 1` and
`1 ≤ ∑_{(u, v) ∈ E} y (u, v) * (d v - d u)`, computed in `ℤ`. The last constraint multiplies the
decision variables `y` and `d`, so the system is a nonlinear integer program. Values of `x` off
`E` do not occur in the constraints.

## Sources

- Dias, Williams, Mumey and Tomescu, arXiv:2209.00042 (2022), Section 3.3, constraints of Lemma 3.
