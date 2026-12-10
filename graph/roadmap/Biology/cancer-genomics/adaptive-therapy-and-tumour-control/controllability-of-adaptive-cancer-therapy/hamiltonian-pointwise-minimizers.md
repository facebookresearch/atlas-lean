# Pointwise minimizers of the model Hamiltonian, in iff form

**Pointwise minimizers of the model Hamiltonian, in iff form** (a variant of Proposition 1 of
the source). Let
`A, B > 0` and `u_max, v_max ≥ 0`, fix a state `w` and a costate `p`, and let `Φ_u`, `Φ_v` be the
switching potentials there. Let `u* = saturatingArgmin A Φ_u u_max`, that is `u* = 0` if
`Φ_u ≥ -A`, `u* = u_max` if `Φ_u ≤ -A (1 + u_max)²`, and `u* = -1 + √(-Φ_u / A)` if
`-A (1 + u_max)² < Φ_u < -A`; let `v* = saturatingArgmin B Φ_v v_max`. Then:
* for every `v`, a dose `u ∈ [0, u_max]` minimizes `H(w, p, ·, v)` on `[0, u_max]` exactly when
  `u = u*`, and is a local minimizer of it on `[0, u_max]` exactly when `u = u*`;
* for every `u`, the same holds for `v ∈ [0, v_max]`, `H(w, p, u, ·)` and `v*`;
* a pair `(u, v) ∈ [0, u_max] × [0, v_max]` minimizes `H(w, p, ·, ·)` on
  `[0, u_max] × [0, v_max]` exactly when `u = u*` and `v = v*`;
* if `-A (1 + u_max)² < Φ_u < -A`, then for every `v`: `0 < u* < u_max`, `∂H/∂u = 0` at `u*`,
  and `∂²H/∂u² > 0` at every `u ∈ [0, u_max]` (the strict Legendre condition);
* if `-B (1 + v_max)² < Φ_v < -B`, then likewise for every `u` in the immunotherapy channel.

Compare `three_regime_pointwise_minimizers`, which states Proposition 1 itself.
