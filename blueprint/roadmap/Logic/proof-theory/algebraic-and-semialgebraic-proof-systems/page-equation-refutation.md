# Equational refutation in page form

**Equational refutation in page form** (Berkholz, Section 2.2, identity (3)):
`∑ i, g i * f i + ∑ j, h j * (X j ^ 2 - X j) = -1 - s` where `s` is a sum of
squares and the `g i` and `h j` are arbitrary polynomials, with `s.totalDegree`,
`(g i * f i).totalDegree` and `(h j * (X j ^ 2 - X j)).totalDegree` all at most
`d`. See `Cslib.Logic.SoS.EquationRefutation` and the fourth conjunct of
`sosCertificateModel`.
