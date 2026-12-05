# First-order Sobolev spaces on open sets

For open $\Omega\subseteq\mathbb R^n$ and $1\le p\le\infty$, use Lebesgue
measure restricted to $\Omega$. The space $W^{1,p}(\Omega)$ consists of real
$L^p(\Omega)$ classes $u$ for which there are $g_i\in L^p(\Omega)$ satisfying

$$
\int_\Omega u\,\partial_i\varphi
=-\int_\Omega g_i\,\varphi\qquad
(\varphi\in C_c^\infty(\Omega),\ 1\le i\le n).
$$

The weak derivatives are unique almost everywhere, and the norm is
$\|u\|_p+\sum_{i=1}^n\|g_i\|_p$.

## Construction

The test functions are smooth real functions with compact support contained in the open set; equality of derivatives is equality of Lebesgue almost-everywhere classes.

## Depends on

- [The space Lp of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Smooth compactly supported tests on an open set](../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [Fréchet derivatives at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Normed vector spaces](../../banach-spaces/normed-spaces/normed-space.md)

## Expansion

Link the local integrability estimates for $L^p$ classes, the
fundamental test-function separation lemma on an open set (Brezis Corollary 4.24), and the proof that
weak derivatives are unique almost everywhere. Construct the derivative-data
subspace and prove that the displayed norm is well defined on its function
classes. A whole-space weak-derivative predicate with default nonintegrable
integrals does not supply these local integrability and uniqueness arguments.

## Sources

- Haim Brézis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Universitext, Springer, 2011, DOI 10.1007/978-0-387-70914-7 — [checked edition](https://www.math.utoronto.ca/almut/Brezis.pdf), §9.1 definition and weak derivative conventions, printed pp. 263–264.
