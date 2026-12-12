# Mykkeltveit's decycling set

For $k \ne 0$, $D_k$ is the set of words `x` of length $k$ over
`Fin σ` such that either $I(x) > 0$ and $I(x') \le 0$ for the rotation $x' =$ `rotateRight x`, or
every rotation `y ∈ tupleRotationOrbit x` has $I(y) = 0$ and `toLex x ≤ toLex y`, that is, `x` is
lexicographically smallest among its rotations, letters compared as numbers.

## Sources

- D. Pellow, L. Pu, B. Ekim, L. Kotlar, B. Berger, R. Shamir and Y. Orenstein, *Efficient minimizer orders for large values of k using minimum decycling sets*, Genome Research 33 (2023), 1154–1161, Methods, Minimum decycling sets (the first positive counterclockwise rotation of each class, and the lexicographically smallest word of a class with all $I(x) = 0$), and the proof of Proposition 1.
