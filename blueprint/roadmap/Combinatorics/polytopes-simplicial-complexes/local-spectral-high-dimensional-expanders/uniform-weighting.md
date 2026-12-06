# Uniform weighting

The function that gives each face with `d + 1` vertices of `K` the mass
`1 / |facesOfCard K (d + 1)|` and every other finite set `0`. It is a weighting when that face set
is nonempty (`uniformWeighting_isWeighting`).

## Remarks

Lubotzky (ICM 2018, Section 3.2) uses a finite pure complex of dimension `d`, with mass `1/|X(d)|`
on each top face; here the formula applies to any family and is identically `0` when `K` has no face
with `d + 1` vertices.
