# Degree-`d` SoS derivation in multiplier-bound form

**Degree-`d` SoS derivation in multiplier-bound form** (Fleming, Kothari and
Pitassi, Definition 3.54): `s + ∑ i, a i * q i = p - c` where `s ∈ Σ²_d`, each
hypothesis `a i` belongs to `P` or is one of the Boolean axioms `X j ^ 2 - X j`
and `-(X j ^ 2 - X j)`, and each multiplier `q i` is a sum of squares with
`(a i).totalDegree + (q i).totalDegree ≤ d`. A zero hypothesis or multiplier
makes the multiplier bound automatic, following the extended-degree convention
of the proved product-bound model. See `Cslib.Logic.SoS.InequalityDerivation`
and the first conjunct of `sosCertificateModel`.
