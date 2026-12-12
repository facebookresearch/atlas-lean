# Exists features of pairwise

A **pairwise (Potts) score** over a finite alphabet factorizes through features of the prefix
and of the suffix of dimension `Ls * card α + 2`. If

`f z = ∑ i, h i (z i) + ∑ i, ∑ j > i, J i j (z i) (z j)`,

with a field `h i` at each position and a coupling `J i j` for each strictly increasing pair of
positions `i < j`, then there are `φp` and `φs` with `f (Fin.append x y) = ⟪φp x, φs y⟫_ℝ` for
every prefix `x` and every suffix `y`, so that the total score of a factorizable library is one
inner product (`sum_factorizableLibrary_eq_inner`).

The proof constructs such features, which the existential does not single out: one coordinate
for each suffix position `l` and letter `b`, carrying the couplings `∑ k, J k (Lp + l) (x k) b`
of the prefix with the letter `b` at that position and, on the suffix side, the indicator of
`y l = b`; and two coordinates carrying the part of the score that the prefix alone contributes
and the part that the suffix alone contributes, each paired with the constant `1`. Dai et al.
(2022, Supplemental Methods, section C.1) give this construction with the indicators on the
shorter of the two segments, of dimension `min Lp Ls * card α + 2`; putting them on the suffix,
as here, matches that dimension when `Ls ≤ Lp`.
