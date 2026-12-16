# Allelopathic phytoplankton model with fear: dynamics, stability and saddle-node

Consider
`x' = b x (1 - x - c y)`, `y' = y (1 / (1 + k x) - y - a x - m x y)` (`field`, with `1 / 0` read as
`0`), forward solutions `γ` (`IsForwardSolution (field a b c k m) γ`: two-sided derivative
`field a b c k m (γ t)` at every `t ≥ 0`) with `x(t) = γ t 0`, `y(t) = γ t 1`, the matrices
`J x y = jacobian a b c k m x y`, the cubic `P = cubic a c k m` and `k* = 1 / a - 1`.

1. *Solutions.* Let `a, b, c, k, m > 0`. From every state `z₀` with `z₀ ≥ 0` a forward solution
   starts. Every forward solution with `x(0), y(0) > 0` has, for all `t ≥ 0`, `x(t) > 0`,
   `y(t) > 0`, `x(t) ≤ max (x(0), 1)` and `y(t) ≤ max (y(0), 1)`; and for every `ε > 0`, eventually
   `1 - c - ε ≤ x(t) ≤ 1 + ε` and `(1 / (1 + k) - a) / (1 + m) - ε ≤ y(t) ≤ 1 + ε`. If `k < k*` and
   `c < 1`, the system is permanent (`IsPermanent`).
2. *Boundary equilibria.* Let `a, b, c, k, m > 0`. A point `(x, y)` with `x = 0` or `y = 0` is an
   equilibrium iff it is `(0, 0)`, `(1, 0)` or `(0, 1)`. Wherever `1 + k x ≠ 0`, `field` has Fréchet
   derivative `J x y` at `(x, y)`. The complex eigenvalues of `J 0 0` are `b` and `1`, and its
   trace–determinant type (`linearType`) is `unstableNode`. Those of `J 1 0` are `-b` and
   `1 / (1 + k) - a`; its type is `stableNode` if `k > k*` and `saddle` if `k < k*`. Those of
   `J 0 1` are `b (1 - c)` and `-1`; its type is `stableNode` if `c > 1` and `saddle` if `c < 1`.
3. *Positive equilibria.* Let `a, b, c, k, m > 0`. A point `(x, y)` with `x, y > 0` is an
   equilibrium iff `0 < x < 1`, `y = (1 - x) / c` and `P(x) = 0`. If `c < 1` and `k < k*`, exactly
   one `x` with `0 < x < 1` has `P(x) = 0`.
4. *Periodic orbits and global stability.* Let `a, b, c, k, m > 0`. For the Dulac function
   `B = 1 / (x y)`, at every `x, y > 0` the partial derivatives `∂(B x')/∂x = -b / y` and
   `∂(B y')/∂y = -(1 + m x) / x` hold and their sum is negative. A forward solution with
   `x(0), y(0) > 0` that has some period `T > 0` on `[0, ∞)` is constant on `[0, ∞)`. If `c < 1`
   and `k < k*`, some `x` with `0 < x < 1` and `P(x) = 0` gives a positive equilibrium
   `E₂* = (x, (1 - x) / c)` whose Jacobian has type `stableNode` and which is globally
   asymptotically stable on the open positive quadrant (`IsGloballyAsymptoticallyStableOn`).
5. *Saddle-node bifurcation.* Let `b, c > 0`, `0 < E < 1`, `k > 0`, `a₁ = aSN c k E`,
   `m_SN = mSN c k E` with `k < 1 / a₁ - 1`, and
   `c_E = (E³ k³ + 3 E² k² + 3 E k + 1) / (3 E² k² + 3 E k + 1)`. Then `c > 1`, `c > c_E` and
   `m_SN > 1 - a₁ c - k`. With `a = a₁` and `m = m_SN`, `P(E) = P'(E) = 0`, and `(a₁, m_SN)` is the
   only pair `(a, m)` of reals for which `P(E) = P'(E) = 0`. With `a = a₁` and `m = m_SN`,
   `E₃* = (E, (1 - E) / c)` is an equilibrium whose Jacobian has determinant `0` and negative
   trace. There are `ε, r > 0` such that, with `a = a₁`, for every real `m` with
   `|m - m_SN| < ε` the equilibria `(x, y)` with `x, y > 0` and `|x - E| < r` are: `E₃*` alone if
   `m = m_SN`; none if `m < m_SN`; and exactly two if `m > m_SN`, one of type `saddle` and one of
   type `stableNode`.
6. *Spatially homogeneous solutions of the diffusive model.* Let `k > 0`. If `γ` is a forward
   solution with `x(0) > 0` (any real `a, b, c, m`), then for every `n`, every set `Ω ⊆ ℝⁿ`, every
   `ρ : ℝⁿ → ℝ` and all real `d₁, d₂`, the pair `u(t, ·) = x(t)`, `v(t, ·) = y(t)` is a classical
   solution for `t > 0` of the diffusive model (`IsClassicalSolution`), and if `Ω` has finite
   volume, `∫_Ω |x(t) - x(0)| → 0` and `∫_Ω |y(t) - y(0)| → 0` as `t → 0⁺`.

Item 5 is stated for every real `m` near `m_SN`, which may be `≤ 0`.
Source's version (Theorem 10, with Section 6.3): for system (6), all parameters positive, with
`a = a₁`, `m > m₁`, `0 < k < k*`, `c > 1` and `c ≠ c_E`, the system undergoes a saddle-node
bifurcation around `E₃*` at `m = m_SN`.

## Sources

- S. Chen, F. Chen, V. Srivastava and R. D. Parshad, arXiv:2309.08383 (2023), version 1: Theorem 1 (positivity), Theorem 2 (boundedness) and Theorem 3 (permanence for `0 < k < k*`, `0 < c < 1`), whose proofs give the eventual bounds ((8)–(11)); Theorem 4 (item 2); Theorem 5 and Table 1 (item 3); Theorem 6 (no limit cycle in the open positive quadrant, by the Bendixson–Dulac criterion with `B = 1 / (x y)`, whose proof excludes periodic solutions); Theorem 7 (global stability of `E₂*`); Theorem 10, as above; and Theorem 12 (for the reaction–diffusion system (30) with constant initial data `c, d > 0`, its dynamics and those of its kinetic system are equivalent). Derived here: the existence of forward solutions, the bounds `max (x(0), 1)` and `max (y(0), 1)`, the uniqueness of `(a₁, m_SN)`, the inequalities `c > 1`, `c > c_E` and `m_SN > 1 - a₁ c - k`, and the direction of the fold.
