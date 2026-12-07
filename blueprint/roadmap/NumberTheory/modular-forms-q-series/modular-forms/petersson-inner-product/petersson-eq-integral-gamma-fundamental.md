# The Petersson pairing as an integral over a fundamental set

For cusp forms `f, g` of
weight `k` on `Γ₀(N)`, `N ≥ 1`, the function `τ ↦ conj (f τ) · g τ · (Im τ)ᵏ`
(`UpperHalfPlane.petersson k f g`) is integrable on the fundamental set
`D = ⋃_{q ∈ SL₂(ℤ)/Γ₀(N)} q⁻¹ · 𝒟` of `Γ₀(N)` (`gammaFundamentalSet`), and the Petersson pairing,
defined as the integral over the standard fundamental domain `𝒟` of the sum over the cosets, is

$$\langle f, g \rangle = \int_D \overline{f(\tau)}\, g(\tau)\, (\operatorname{Im}\tau)^k
  \, d\mu(\tau).$$

In particular the integral `∫_D f ḡ yᵏ` of Rankin's unfolding identity is `petersson g f`.

The summand of the coset `q` is `petersson k f g (q⁻¹ τ)` (`UpperHalfPlane.petersson_slash_SL`),
and the integral over `D` is the sum over the cosets of the integrals over `q⁻¹ · 𝒟`
(`integral_gammaFundamentalSet_eq_finsum_integral_fd`). Integrability holds because the product
is bounded (`CuspFormClass.petersson_bounded_left`) and `D` has finite volume.

## Sources

- worked out here from the definitions.
