# Affine Smale horseshoe map

Let `lam > 2` and `0 < mu < 1/2` be real constants, let
`I 0` and `I 1` be disjoint closed intervals of length `1 / lam` inside `[0, 1]`, and let `J 0`
and `J 1` be disjoint closed intervals of length `mu` inside `[0, 1]`. A `C¹` diffeomorphism `F`
of the plane (modelled as an `Equiv.Perm` with `C¹` forward map and `C¹` inverse) is an affine
Smale horseshoe map with horizontal strips `Hᵢ = [0, 1] × I i` and vertical strips
`Vᵢ = J i × [0, 1]` when:

1. `F(H₀) = V₀` and `F` is affine on `H₀` with constant diagonal Jacobian `diag(μ, λ)`: for some
  fixed stretches `sx`, `sy` with `sx = μ` and `sy = λ` (hence `|sx| = μ`, `|sy| = λ` and
  `sx * sy > 0`) and some fixed translation `c`, `F x = c + (sx * x₀, sy * x₁)` for all
  `x ∈ H₀`.
2. `F(H₁) = V₁` and `F` is affine on `H₁` with constant diagonal Jacobian either `diag(μ, λ)`
  or `diag(-μ, -λ)`: for some fixed stretches `sx`, `sy` with
  `(sx = μ ∧ sy = λ) ∨ (sx = -μ ∧ sy = -λ)` (hence `|sx| = μ`, `|sy| = λ` and `sx * sy > 0`)
  and some fixed translation `c`, `F x = c + (sx * x₀, sy * x₁)` for all `x ∈ H₁`. The two
  global sign conventions are orientation preserving on both strips, or both axes reversed on
  `H₁`; both preserve planar orientation since the Jacobian determinant `sx * sy = μ * λ > 0`.
3. every point of `S ∖ (H₀ ∪ H₁)` is mapped strictly outside `S`, `F(S) ∩ S = V₀ ∪ V₁`, and
  `F⁻¹(S) ∩ S = H₀ ∪ H₁`.

The source page also allows `F` to be a diffeomorphism onto a planar disk containing `S` rather
than of the whole plane; this formalization takes the global reading.

## Sources

- S. Smale, "Differentiable dynamical systems", Bulletin of the American Mathematical Society 73 (1967), no. 6, 747–817, Section I.5 (the horseshoe diffeomorphism), https://doi.org/10.1090/S0002-9904-1967-11798-1; A. Katok and B. Hasselblatt, Introduction to the Modern Theory of Dynamical Systems, Cambridge University Press, 1995, Section 2.5 (hyperbolic sets and the linear horseshoe), https://doi.org/10.1017/CBO9780511809187; J. Guckenheimer and P. Holmes, Nonlinear Oscillations, Dynamical Systems, and Bifurcations of Vector Fields, Springer, 1983, Section 5.1, https://doi.org/10.1007/978-1-4612-1140-2.
