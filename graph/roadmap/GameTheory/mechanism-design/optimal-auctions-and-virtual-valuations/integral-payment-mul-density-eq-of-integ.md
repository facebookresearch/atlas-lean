# Myerson's revenue identity (4.10) for an integrable density

Let `a ≤ b`, let `f` be
integrable on `[a, b]` with `∫_a^b f = 1` (no continuity or positivity is assumed), and let
`(Q, P)` be incentive compatible on `[a, b]`. With `F t = ∫_a^t f`, the payment weighted by `f`
equals `Q` integrated against the virtual-surplus density `t f(t) - (1 - F t)`, minus the
utility of the lowest type: `∫_a^b P f = ∫_a^b (t f(t) - (1 - F t)) Q(t) dt - U a`. For a
signed `f` this is an identity of weighted integrals; when moreover `f ≥ 0`, so that `f` is a
probability density, the left side is the expected payment. Where `f t ≠ 0` the integrand is
`φ(t) Q(t) f(t)` with Myerson's virtual value `φ` (`virtualValue_mul_density`).
