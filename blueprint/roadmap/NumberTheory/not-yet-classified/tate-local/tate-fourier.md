# Local Fourier transform

`tateFourier ψ μ f y = ∫ x, f x * ψ (x * y) ∂μ`
(`tateFourier_apply`), in the plus convention: the kernel `ψ (x * y)` and no normalizing
constant, as in Definition 4.7 of Poonen's notes. Tate's thesis uses the complex conjugate of
its additive character instead, which is this kernel for the conjugate character (see the
module docstring). It is `NumberField.AdelicFourier.fourierIntegral`, whose kernel is
`ψ (-(x * y))`, for the inverse character `ψ⁻¹`; equivalently,
`tateFourier ψ μ f y = fourierIntegral ψ μ f (-y)` (`tateFourier_eq_fourierIntegral_neg`).
For any additive character and measure this is a Bochner integral, `0` where the integrand
is not integrable. It is the classical Fourier transform when `K` is a local field, `μ` is an
additive Haar measure and `ψ` is a continuous, nontrivial unitary character (`‖ψ x‖ = 1` for
all `x`); for a continuous nontrivial `ψ` that is not unitary, such as `x ↦ exp x` on `ℝ`, it
is a Laplace-type transform instead.
