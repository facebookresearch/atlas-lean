# Sos Certificate Model

The page's SoS certificate model in one proposition: the multiplier-bound
formulations agree with the proved product-bound model `Cslib.Logic.SoS` (the
inequality derivation, the inequality refutation and the mixed derivation); the
certificate degree is the maximum term degree and,
for a refutation, the maximum product degree; the monomial size counts the
nonzero monomials of each summand separately; splitting a nonzero equation `f` into two
inequalities, with sum-of-squares multipliers `q₊` and `q₋` whose products `f q₊` and
`(-f) q₋` have degree at most `d`, gives a combined multiplier `q₊ - q₋` of degree at most
`2 * ((d - deg f) / 2)` (natural-number subtraction); and
for `f = x₁` at `d = 2` that bound is `0` while the equational term `x₂ * x₁`
has degree `2`. Sources: Fleming, Kothari and Pitassi, Definitions 3.54 and
3.55 and the complexity measures after them (ECCC TR19-106, revision 3, 2020
numbering), https://doi.org/10.1561/0400000086; Berkholz, Section 2.2,
identity (3), https://doi.org/10.4230/LIPIcs.STACS.2018.11.
