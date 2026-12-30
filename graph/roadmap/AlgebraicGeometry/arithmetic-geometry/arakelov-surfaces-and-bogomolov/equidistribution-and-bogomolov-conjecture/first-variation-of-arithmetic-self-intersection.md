# First variation of an arithmetic self-intersection

Let $X$ be a projective variety of dimension $d\ge 1$ over a number field $K$.
Let $\bar L$ be an ample line bundle $L$ on $X$ with a semipositive adelic metric
induced by a relatively semipositive hermitian line bundle on a projective,
flat, integral model over $\mathcal O_K$. Fix an archimedean place $v$
represented by $\sigma:K\hookrightarrow\mathbb C$. Let $f$ be a smooth real
test on $Y=X_\sigma(\mathbb C)$, invariant under conjugation if $v$ is real.

Use Yuan's normalised place norms: in a point height computed with a section
$s$ of $L$ nonzero on the Galois orbit, the term at $v$ is the orbit average
of $-\log\lVert s\rVert_v$, with no further place weight. For $t\in\mathbb R$,
let $\bar L_t$ have norm $e^{-tf}\lVert\cdot\rVert_v$ at $v$ and the original
norms elsewhere. Write $I(t)=\hat c_1(\bar L_t)^{d+1}$ for the arithmetic
self-intersection, so that the normalised height of $X$ in this convention is
$I(t)/((d+1)\deg_L(X))$.

As $t\to 0$,

$$
I(t)=I(0)+(d+1)t\int_Y f\,c_1(\bar L)_v^d+O(t^2),
$$

where $c_1(\bar L)_v^d$ is the curvature measure of the original metric, of
total mass $\deg_L(X)$.

## Depends on

- [Smooth tests at an archimedean place](smooth-tests-for-weak-convergence.md)
- [Adelic line bundles, their heights and intersection numbers (Zhang)](adelic-line-bundles-and-their-heights.md), for the adelic metric and the normalised place norms
- [Arithmetic varieties and hermitian vector bundles](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-variety.md)
- [Positivity of hermitian line bundles](../../../arakelov-geometry/arithmetic-positivity-and-volumes/positivity-of-hermitian-line-bundles.md)
- [Arithmetic degree and arithmetic intersection numbers](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-intersection-numbers.md)
- [Geometric degrees as integrals of first Chern forms](../../../arakelov-geometry/arithmetic-intersection-theory/geometric-degrees-as-integrals-of-chern-forms.md)
- [Big O along a filter](../../../../Analysis/asymptotic-analysis/big-o-along-a-filter/eventual-domination-by-one-constant.md)

## Proof depends on

- [Symmetry, multilinearity and change of metric in one factor](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-intersection-numbers.md)
- [Resolution of singularities of quasi-projective varieties](../../../birational-geometry/resolution-of-singularities/resolution-of-singularities-of-quasi-projective-varieties.md)
- [First Chern form of a smooth metric on a complex variety](../../../arakelov-geometry/adelic-metrics-and-heights/first-chern-form-on-a-complex-variety.md), for the curvature of the twist as a function of $t$

## Sources

- Xinyi Yuan, *Big line bundles over arithmetic varieties*, Inventiones Mathematicae
  173 (2008), 603–649, arXiv:math/0612424v2, §2.1, p. 8 (model intersections),
  §3.1, pp. 32–33 (place norms and height conventions), and §3.2, pp. 36–39
  (metric twist before Lemma 3.3 and the height expansions at the foot of p. 38).
