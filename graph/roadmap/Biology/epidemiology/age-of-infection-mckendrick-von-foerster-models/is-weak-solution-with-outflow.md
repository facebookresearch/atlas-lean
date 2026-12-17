# Is Weak Solution With Outflow

A **weak solution with outflow** `Λ` of model (M1) on `[0, ∞)`: susceptibles `S(t)`,
infectives `I(t)` and immune density `r(t, z)` such that, for `t ≥ 0`,
* `r(t, ·)` is integrable on `[zmin, zmax]` and `t ↦ r(t, ·)` is continuous into
  `L¹(zmin, zmax)` on `[0, ∞)`; `S` and `I` are continuous on `[0, ∞)`;
* the total population `N(t) = S(t) + I(t) + ∫ r(t, ·)` is positive;
* `Λ` is integrable on `[0, t]`, and `S(t) = S(0) + ∫_0^t (b(N) - β S I / N - d S + Λ) ds` and
  `I(t) = I(0) + ∫_0^t (β S I / N - (γ + d + dI) I) ds`, the integrands being integrable;
* for every `C¹` test function `f`,
  `∫ f r(t) = ∫ f r(0) + ∫_0^t immuneRate P (S s) (I s) (r s) (Λ s) f ds`, the integrand being
  integrable on `[0, t]`.
Values at `t < 0`, and of `r(t, z)` for `z ∉ [zmin, zmax]`, are not read.
