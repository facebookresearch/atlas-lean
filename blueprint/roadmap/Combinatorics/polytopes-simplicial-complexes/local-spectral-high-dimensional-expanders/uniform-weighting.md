# Uniform weighting

The function that gives each face with `d + 1` vertices of `K` the mass
`1 / |facesOfCard K (d + 1)|` and every other finite set `0`. It is a weighting when that face set
is nonempty (`uniformWeighting_isWeighting`).

## Remarks

**The source's claims beyond the statement above.** Lubotzky (ICM 2018, §3.2) gives a finite pure
simplicial complex of dimension `d` the weight
`w(F) = |{G ∈ X(d) : G ⊇ F}| / (|X(d)| · C(d + 1, i + 1))` for `F ∈ X(i)`, which at the top rank is
`1/|X(d)|`. Here the top-rank formula is applied to any family and is identically `0` when `K` has
no face with `d + 1` vertices.
