# Diameters of simple rational polytopes

- [Do simple rational polytopes have superpolynomial distances with subpolynomially large face moves?](superpolynomial-distance-with-face-moves.md)

- [Ordinary polytope graph diameters grow superpolynomially](ordinary-polytope-diameters-grow-superpolynomially.md)

- [No uniform $C(f+1)^k$ bound for vertex distances in simple rational polytopes](no-uniform-polynomial-bound-for-simple-rational-polytope-diameters.md)

- [The polynomial Hirsch conjecture](polynomial-hirsch-conjecture.md)

- [Combinatorial diameter of a polytope](combinatorial-diameter-of-a-polytope.md)

- [Is there large face-move distance at prescribed dimension and excess?](large-face-move-distance-at-prescribed-dimension-and-excess.md)

- [Facets and vertex graphs of polytope products](facets-and-vertex-graphs-of-polytope-products.md)

- [Comparing face-move and ordinary graph distances](face-move-distance-comparison.md)
- [Face Move Graph](face-move-graph.md)

## Growth reformulation for a fixed sequence

Let $a_n$ be a fixed real sequence indexed by the positive integers. In these two formulations, each threshold may depend on the exponent or the [polynomial](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) being tested, but the sequence may not change.

Suppose $n^q\le a_n$ eventually for every real $q$. Fix a real polynomial $p$ and choose a natural number $k$ strictly greater than its degree (take any positive $k$ if $p=0$). By [Mathlib, `Polynomial.isLittleO_atTop_of_degree_lt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Polynomial/Basic.lean#L79-L85), the polynomial is little-o of $X^k$ at $+\infty$. In particular, for all sufficiently large positive integers $n$,

$$
p(n)\le |p(n)|\le \tfrac12 n^k < n^k.
$$

The first hypothesis at exponent $k$ gives $n^k\le a_n$ eventually. Taking the larger of the two thresholds yields $p(n)<a_n$ for all sufficiently large $n$.

Conversely, suppose $p(n)<a_n$ eventually for every real polynomial $p$. Given a real $q$, choose a natural number $k\ge q$ and apply that hypothesis to $p=X^k$. For $n\ge1$, [monotonicity in the real exponent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L617-L619) and [agreement with natural powers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Real.lean#L61) give $n^q\le n^k$. Thus $n^q\le n^k<a_n$ eventually. This compares the two growth conditions; it does not establish either condition for polytope diameters or identify the families in the two cited theorem statements.
