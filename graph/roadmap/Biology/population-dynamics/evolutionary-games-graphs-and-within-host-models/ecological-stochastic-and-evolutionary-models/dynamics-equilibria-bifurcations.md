# Allee–fear competition model: dynamics, equilibria, stability and bifurcations

Let `a, b > 0` and `0 < p < 1`, and consider the model
`x' = xDot a p q x y = x ((1 - x) (x - p) / (1 + q y) - a y)`,
`y' = yDot b c x y = b y (1 - y - c x)`.
Write `A₁ = quadA a c q`, `A₂ = quadB a c p q`, `A₃ = quadC a p q`, `Δ = disc a c p q`,
`x₁ = rootLow a c p q`, `x₂ = rootHigh a c p q` and `J = jacobian a b c p q`.

1. *Basic properties.* Let `c, q > 0` and let `(x, y)` be a forward solution on `[0, ∞)`
   (`IsForwardSolution a b c p q x y`).
   * If `x 0 > 0` and `y 0 > 0`, then for every `t ≥ 0`: `0 < x t`, `0 < y t`,
     `x t ≤ max (x 0) 1`, `y t ≤ max (y 0) 1` and `y t ≤ logistic b 1 (y 0) t` (the solution of
     `y' = b y (1 - y)` with the same initial value); for every `ε > 0` eventually
     `y t ≤ 1 + ε`; and `limsup y ≤ 1` as `t → ∞`.
   * If `0 < x 0 ≤ p`, `y 0 ≥ 0` and `(x 0, y 0) ≠ (p, 0)`, then `x t → 0`, and
     `(x t, y t) → (0, 1)` if `y 0 > 0`, `(x t, y t) → (0, 0)` if `y 0 = 0`.
2. *Equilibria.* Let `c, q > 0`. A point `(x, y)` with `x = 0` or `y = 0` has
   `xDot a p q x y = 0` and `yDot b c x y = 0` iff it is `(0, 0)`, `(1, 0)`, `(p, 0)` or
   `(0, 1)`; and `(x, y) ∈ interiorEquilibria a b c p q` iff `0 < x`, `0 < 1 - c x`,
   `y = 1 - c x` and `A₁ x² + A₂ x + A₃ = 0`.
3. *Number of interior equilibria.* Let `c, q > 0`.
   * If `Δ > 0`, `2 A₁ + A₂ > 0` and `c < 1`, then `x₁ < x₂` and the interior equilibria are
     exactly `(x₁, 1 - c x₁)` and `(x₂, 1 - c x₂)`.
   * If `Δ = 0`, `2 A₁ + A₂ > 0` and `c < 1`, then `x₁ = x₂` and the only interior equilibrium is
     `(x₁, 1 - c x₁)`.
   * If `c > 1` and `p < 1 / c`, then `Δ > 0` and the only interior equilibrium is
     `(x₁, 1 - c x₁)`.
   * At `c = 1`, for every `q > 0`: the roots of `A₁ x² + A₂ x + A₃` are `1` and
     `(a + a q + p) / (a q + 1)`; `a + p < 1` iff `Δ > 0` and `2 A₁ + A₂ > 0`; if `a + p < 1`,
     then `x₁ = (a + a q + p) / (a q + 1)` and the only interior equilibrium is `(x₁, 1 - x₁)`;
     if `a + p ≥ 1`, there is none.
4. *Linearization.* Let `c, q > 0`. Wherever `1 + q y ≠ 0`, `field a b c p q` has Fréchet
   derivative `J x y` at `(x, y)`. The complex eigenvalues of `J 1 0` are `p - 1` and
   `b (1 - c)`, and `linearType` of its trace and determinant is `stableNode` for `c > 1` and
   `saddle` for `c < 1`. The complex eigenvalues of `J p 0` are `p (1 - p)` and `b (1 - c p)`,
   and its type is `unstableNode` for `p < 1 / c` and `saddle` for `p > 1 / c`. At an interior
   equilibrium `(x, 1 - c x)`, the type of `J x (1 - c x)` is `saddle` if `x = x₁` and `Δ > 0`,
   `stableNode` if `x = x₂` and `Δ > 0`, and `degenerate` with negative trace if `Δ = 0`.
   With item 3, `(x₁, 1 - c x₁)` is a saddle for `c < 1` with `Δ > 0` and `2 A₁ + A₂ > 0`, for
   `c > 1` with `p < 1 / c`, and for `c = 1` with `a + p < 1` (in each case `Δ > 0`); and
   `(x₂, 1 - c x₂)` is a stable node for `c < 1` with `Δ > 0` and `2 A₁ + A₂ > 0`.
5. *Transcritical bifurcation at `c = 1`.* For `q > 0` and `a + p ≠ 1` there are `δ, r > 0` and
   `E : ℝ → ℝ × ℝ` with `E 1 = (1, 0)`, continuous at `1`, such that for every `c` with
   `|c - 1| < δ`: `E c` lies within distance `r` of `(1, 0)`, and the points within distance `r`
   of `(1, 0)` where both right-hand sides vanish are exactly `(1, 0)` and `E c`; the second
   coordinate of `E c` is positive iff `(1 - c) (1 - a - p) > 0` and negative iff
   `(1 - c) (1 - a - p) < 0`; for `c < 1` the type of `J 1 0` is `saddle` and that of `J` at
   `E c` is `stableNode`; for `c > 1` they are `stableNode` and `saddle`.
6. *Saddle-node bifurcation in `q`.* Let `0 < c < 1` and `q⋆ = qStar a c p`. Then `Δ = 0` iff
   `q = q⋆`, and `Δ > 0` iff `q < q⋆` (every real `q`). For `q > 0`: if `2 A₁ + A₂ > 0`, there
   are exactly two interior equilibria when `q < q⋆` and exactly one when `q = q⋆`; and there is
   none when `q > q⋆`. If `2 A₁ + A₂ > 0` at `q = q⋆`, then `2 A₁ + A₂ > 0` at every `q < q⋆`.
   If `q⋆ > 0`, then `x₁ = x₂` at `q = q⋆`, and `x₁`, `x₂` are continuous in `q` at `q⋆`.

Items 5 and 6 state the two bifurcations through the equilibria on either side of the bifurcation
value and their linear types; they do not verify Sotomayor's transversality conditions. At the
nonhyperbolic equilibria (`(1, 0)` at `c = 1`, `(p, 0)` at `p = 1 / c`, and the interior
equilibrium for `Δ = 0`) the theorem gives the linearization: one eigenvalue `0`, the other
`p - 1 < 0`, `p (1 - p) > 0`, or the negative trace. The source's classification of these as
saddle-nodes or a nonhyperbolic saddle uses center-manifold normal forms.

Derived here, not stated in the source: the bounds `y t ≤ max (y 0) 1` and
`y t ≤ logistic b 1 (y 0) t`; that the four points of item 2 are the only equilibria on the whole
axes; `Δ > 0` for `c > 1` and `p < 1 / c`; at `c = 1`, the root `(a + a q + p) / (a q + 1)`
(Section 5.1 notes that `E₂*` merges with `E₁` there), the equivalence of `a + p < 1` with `Δ > 0`
and `2 A₁ + A₂ > 0`, and the absence of interior equilibria for `a + p ≥ 1`; that the matrix
(4.1) is the Fréchet derivative at every point with `1 + q y ≠ 0`; the negative trace at the
interior equilibrium for `Δ = 0` (Section 4.2 gives its zero determinant); the monotonicity of
`2 A₁ + A₂` in item 6; and items 5 and 6 in the form stated.

## Sources

- S. Chen, F. Chen, V. Srivastava and R. D. Parshad, *Dynamical analysis of a Lotka–Volterra competition model with both Allee and fear effects*, International Journal of Biomathematics 17 (2024), no. 8, 2350077; numbering as in arXiv:2303.04919 v1: Propositions 2.1, 2.3 and 2.4, the Jacobian (4.1), Theorems 3.1, 4.1, 4.2, 4.3, 5.1 and 5.2, and Section 5.2. The source's own versions, where they differ: * Section 3 lists `(0, 0)`, `(1, 0)`, `(p, 0)` and `(0, 1)` as the equilibria on the boundary of the first quadrant. * Proposition 2.4 prints the limit `(0, 0)` for every `y 0 ≥ 0`. * Theorem 3.1 states the case `c > 1` in three parts, each with `Δ > 0` and `0 < p < 1 / c` and each giving exactly one positive equilibrium `E₁*`: Case I.1(c) for `2 A₁ + A₂ > 0` and `1 < c ≤ 1 + 1 / q`, Case I.2(a) for `2 A₁ + A₂ < 0` and `1 < c < 1 + 1 / q`, and Case I.3(a) for `2 A₁ + A₂ = 0` and `c > 1`. * Section 5.2 states that for `2 A₁ + A₂ > 0` and `0 < c < 1` there are `0`, `1` and `2` positive equilibria when `Δ < 0`, `Δ = 0` and `Δ > 0`. Theorem 5.1 states a transcritical bifurcation around `E₁` at `c = 1` for `p ≠ 1 - a`, and Theorem 5.2 a saddle-node bifurcation around `E₃*` at `q = q*` for `2 A₁ + A₂ > 0` and `0 < c < 1`; the source verifies both with Sotomayor's transversality conditions.
