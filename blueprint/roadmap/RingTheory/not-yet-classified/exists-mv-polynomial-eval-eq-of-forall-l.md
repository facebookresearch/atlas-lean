# Functions polynomial of bounded degree along lines are polynomial functions

**Functions polynomial of bounded degree along lines are polynomial functions** (Milne,
Lemma 10.12, with the degree bound its proof uses). Let `V` be a vector space over an infinite
field `K`, let `d` be a natural number, and let `f : V → K` be a function such that for all
`v w : V` the function `x ↦ f (x • v + w)` on `K` is given by a polynomial in `K[X]` of degree at
most `d`. Then for every finite family `v : Fin n → V` and every `w : V` there is a polynomial
`P ∈ K[X₀, …, Xₙ₋₁]`, of degree at most `d` in each variable, with
`f (∑ i, x i • v i + w) = P(x)` for all `x : Fin n → K`.

The proof is Milne's induction on `n`: the hypothesis for the line through `v 0` writes
`f (x₀ • v 0 + u)` as a polynomial of degree at most `d` in `x₀`, and Lagrange interpolation at
`d + 1` distinct points of `K` writes its coefficients through the values at those points, which
are polynomial in the other coordinates by induction.

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008), Chapter I, §10, the definition of polynomial functions and Lemma 10.12 with its proof, p. 47. Milne states the lemma without the bound `d`; his proof writes each restriction with one degree `d`, and its application to the degree on `End⁰(A)` has the bound `2g`.
