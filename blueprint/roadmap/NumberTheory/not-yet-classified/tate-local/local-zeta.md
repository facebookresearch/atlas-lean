# Local zeta integral

`Z(f, χ, s) = ∫ f(x) χ(x) modulus(x) ^ s d×x` for the measure
`d×x = mulMeasure μ` of the additive Haar measure `μ`, where `χ` is extended by zero to `K` as
the multiplicative character `MulChar.ofUnitHom χ`. This is a Bochner integral: for a
continuous `χ` on a local field it is Tate's zeta integral, up to the normalization of the
multiplicative Haar measure, where the integrand is integrable (see `IsLocalZetaAdmissible`),
and it is `0` where the integrand is not integrable, not the value of Tate's meromorphic
continuation.
