# De Casteljau evaluation

For control points `c 0, ..., c n` in a real vector space and
every real `t`, the last point `c^n_0` of the de Casteljau triangle is the point at `t` of the
Bézier curve of degree `n`. Applied to `fun j => c (i + j)`, it says that `c^r_i` is the point at
`t` of the Bézier curve of `c i, ..., c (i + r)`. These are the vector-valued forms of Floater's
Theorems 1.6 and 1.7, which are stated for real coefficients.
