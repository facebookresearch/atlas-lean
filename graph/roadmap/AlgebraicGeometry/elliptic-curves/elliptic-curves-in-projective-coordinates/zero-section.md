# The zero section of the projective Weierstrass scheme

Let `W` be a Weierstrass curve
over a commutative ring `R`. This is the morphism `Spec R → Proj S_W` given by the point
`z = w = 0` of the chart at infinity, that is, `Spec` of the evaluation `B_W → R` at
`z = w = 0` (`evalAtInfinity`) followed by `chartAtInfinity W`: the point `O = (0 : 1 : 0)`. It
is a section of the structure morphism (`zeroSection_projectiveSchemeToSpec`).

## Sources

- J. S. Milne, *Elliptic Curves*, second edition, World Scientific, 2021, author's version <https://jmilne.org/math/Books/EC2.pdf>, Example 4.20, p. 38 (the point at infinity `(0 : 1 : 0)`); B. Conrad, *Minimal models for elliptic curves*, 2015, <http://math.stanford.edu/~conrad/papers/minimalmodel.pdf>, §2, Definition 2.1, p. 2 (the identity section corresponding to `[0, 1, 0]`).
