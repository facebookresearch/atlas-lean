# Newton polygons and monomial divisibility under field embeddings

Let $\iota:K\to L$ be an embedding of fields and $f\in K[X,Y]$ a nonzero polynomial.
Write $\iota_*f\in L[X,Y]$ for the result of applying $\iota$ to the coefficients and
fixing $X,Y$. For a bivariate polynomial $g$, write $N(g)$ for the convex hull in
$\mathbb R^2$ of the pairs $(a,b)$ for which $X^aY^b$ has nonzero coefficient in $g$.

Then $N(\iota_*f)=N(f)$ as nonempty lattice polytopes. For all nonnegative integers $r,s$,

$$
X^rY^s\mid f\text{ in }K[X,Y]
\quad\Longleftrightarrow\quad
N(f)\subseteq [r,\infty)\times[s,\infty)
\quad\Longleftrightarrow\quad
X^rY^s\mid\iota_*f\text{ in }L[X,Y].
$$

In particular, divisibility by $X$ and divisibility by $Y$ are each preserved and reflected.
For $r=s=0$ the monomial is $1$, and all three conditions hold.

## Expansion

Treat preservation of the exponent set separately from the equivalence between a common
monomial divisor and lower bounds on the two coordinates of the polygon.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Multivariate polynomials over a commutative semiring](../../multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Divisibility in a semigroup](../../../divisibility-and-gcd/divisibility-in-a-semigroup/statement.md)
- [Newton support](../newton-support.md)
- [Newton polygon](../newton-polygon.md)
- [Lattice polytopes](../../../../Combinatorics/polytopes-simplicial-complexes/ehrhart-polynomials-with-roots-on-the-canonical/lattice-polytope.md)

## Proof depends on

- [Support under an injective coefficient map](support-under-injective-coefficient-maps.md)
- [Membership in the Newton support](../mem-newton-support.md)
- [The Newton support lies in the Newton polygon](../newton-support-subset-newton-polygon.md)
- [Convex hull as the smallest convex superset](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-sets-and-convex-hulls/convex-hull-as-the-smallest-convex-superset.md)

## Sources

The polygon equality and the monomial divisibility criterion are derived here, with the
Newton polygon and lattice polytope conventions listed above.
