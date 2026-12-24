# Approximating a harmonic comparison function from above on a closed disc

Let $D=\{z\in\mathbb C:|z-c|<R\}$, with $0<R<\infty$. Suppose $g:\overline D\to\mathbb R$ is continuous on $\overline D$ and harmonic in $D$. For every $\varepsilon>0$ there is a real function $h$ harmonic on an open neighborhood of $\overline D$ such that

$$g(z)\le h(z)\le g(z)+\varepsilon\qquad(z\in\overline D).$$

Consequently, in the disc comparison test for subharmonicity one can use only majorants harmonic on a neighborhood of the closed disc. The approximation is one-sided even on the boundary; it is not an assertion that $g$ itself extends harmonically.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): harmonicity means $C^2$ in the open disc, with the sum of the two real pure second derivatives zero there.
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md): the boundary values of $g$ are part of its continuous extension to the closed disc.
- [Closure of a subset](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md): $\overline D$ is the closure of the open disc.
- [Topological space](../../../Topology/topological-spaces/topological-space.md): open sets, for the open neighborhood of $\overline D$.
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md): a larger concentric open disc gives the required neighborhood.
- [Is Continuous Subharmonic On](../subharmonic-functions/is-continuous-subharmonic-on.md): the comparison condition here is that a harmonic boundary majorant also majorizes on the interior; the same test reduction applies when the function being tested is upper semicontinuous and may take the value $-\infty$.

## Proof depends on

- [Compactness by finite subcovers](../../../Topology/compactness/compact-subsets/finite-subcover.md): continuity on the compact closed disc gives uniform continuity. Explicitly, cover it by balls $B(x,\delta_x/2)$ with oscillation relative to $g(x)$ less than $\varepsilon/4$ on $B(x,\delta_x)\cap\overline D$. From a finite subcover take the minimum of the half-radii: points closer than this have $g$-values differing by less than $\varepsilon/2$. Take $0<t<1$ sufficiently close to one that $(1-t)R$ is below that minimum. Then $|g(c+t(z-c))-g(z)|<\varepsilon/2$ throughout $\overline D$.
- [Chain rule for Jacobian matrices](../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): define $h(z)=g(c+t(z-c))+\varepsilon/2$ for $|z-c|<R/t$. The argument stays in $D$ on this larger open disc. Applying the real chain rule twice shows $\Delta h(z)=t^2(\Delta g)(c+t(z-c))=0$. The shift up by $\varepsilon/2$ and the uniform estimate give both claimed inequalities. For the comparison assertion, if the function being tested lies below $g$ on the circle, then it lies below each $h$ there. The restricted test bounds it by $h\le g+\varepsilon$ inside. Letting $\varepsilon$ decrease to zero recovers comparison with $g$; the converse simply restricts the tests.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=82), v4.5 (December 9, 2026), §2.4: the approximation and its comparison consequence are posed as an exercise in Exercise 2.4.13, printed p. 82. The reduction is explicitly used in the proof of Theorem 2.5.6, (iv) ⇒ (i), p. 93; the comparison definition is Definition 2.4.1, p. 78.
