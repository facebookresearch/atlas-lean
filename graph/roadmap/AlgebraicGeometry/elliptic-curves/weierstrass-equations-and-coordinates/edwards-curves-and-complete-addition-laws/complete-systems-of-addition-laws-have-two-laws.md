# A complete system of addition laws needs exactly two laws

On an elliptic curve in Weierstrass form, the smallest complete system of addition laws has two laws, and two laws forming a complete system both have bidegree $(2,2)$ (Bosma–Lenstra).

**Theorem.** Let $E$ be an elliptic curve over a field $k$ given by a Weierstrass equation. The smallest cardinality of a complete system of addition laws on $E$ is two, and if two addition laws form a complete system then each of them has bidegree $(2,2)$.

In particular no single addition law is free of exceptional pairs over all extensions of $k$.
By contrast, suppose that $k$ has characteristic different from $2$ and that a
[twisted Edwards curve](twisted-edwards-curve.md) has distinct nonzero coefficients
$a,d\in k$ with $a$ a square and $d$ a nonsquare. The
[completeness of its addition law](twisted-edwards-addition-law-is-complete.md)
concerns only the affine $k$-points.

## Depends on

- [The projective Weierstrass curve](../elliptic-curves-in-projective-coordinates/projective-scheme.md)
- [The group of nonsingular projective points on a Weierstrass curve](nonsingular-projective-weierstrass-group.md)
- [Addition laws and complete systems on a Weierstrass curve](addition-laws-on-a-weierstrass-curve.md)

## Proof depends on

- [Nonsingularity of the projective cubic for nonzero discriminant](../weierstrass-curves/singular-points-of-weierstrass-cubics/nonsingular-of-ne-zero.md)
- [An elliptic curve is an abelian variety of dimension one (item 1)](../../principal-polarization-of-an-elliptic-curve.md)
- [Multiplication by $m$ has degree $m^2$](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/degree-of-multiplication-by-m.md)
- [Intersection numbers of divisors are invariant under linear equivalence](../../../abelian-varieties/rigidity-line-bundles-and-duality/isogenies-over-a-field/self-intersection-of-a-very-ample-divisor-proof/intersection-numbers-under-linear-equivalence.md)
- [Exceptional pairs of addition laws of bidegree (2,2)](exceptional-pairs-of-bidegree-two-two-addition-laws.md)

## Expansion

Let $O=(0:1:0)$ be the origin of $E$. On $E\times E$ write $V,H,\nabla$ for the pullbacks
of the divisor $(O)$ under the first projection, the second projection and addition, respectively.
For an integer $n$, let $\Gamma_n$ be the graph of multiplication by $n$ on $E$.

The remaining prerequisites are:

- The effectivity, support and linear equivalence class of the exceptional divisor of a nonzero addition law of given bidegree.
- The self-intersections and pairwise intersection numbers of $V,H,\nabla$.
- The intersection numbers of $V,H,\nabla$ with $\Gamma_n$.

## Sources

- W. Bosma and H. W. Lenstra, Jr., "Complete systems of two addition laws for elliptic curves", *Journal of Number Theory* 53(2):229–240, 1995, doi:10.1006/jnth.1995.1088, author-hosted scan of the printed article, <https://www.math.ru.nl/~bosma/pubs/JNT1995.pdf>, Theorem 1 (p. 230), the first paragraph of p. 231, and Section 3 (pp. 233–234).
