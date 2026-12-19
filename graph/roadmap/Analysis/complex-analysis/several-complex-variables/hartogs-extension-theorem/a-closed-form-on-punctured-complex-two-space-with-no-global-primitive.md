# A closed Dolbeault form on punctured complex two-space with no global primitive

Put $U=\mathbb C^2\setminus\{(0,0)\}$ with coordinates $(z,w)$, and write $r=|z|^2+|w|^2$. Define a $(0,1)$-form $\eta$ by its two local primitives:

$$\eta=\bar\partial\!\left(\frac{\bar w}{zr}\right)\quad(z\ne0),\qquad \eta=\bar\partial\!\left(-\frac{\bar z}{wr}\right)\quad(w\ne0).$$

These expressions agree on their overlap and define a smooth, $\bar\partial$-closed form on $U$. There is no smooth $f:U\to\mathbb C$ with $\bar\partial f=\eta$ on all of $U$. Thus **this form** represents a nonzero class in $H^{0,1}_{\bar\partial}(U)$.

## Depends on

- [Dolbeault complex and cohomology](../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/dolbeault-complex-and-cohomology.md): a closed $(0,1)$-form represents zero exactly when it is the barred derivative of a single smooth function on the domain.
- [Bar Deriv Along](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md): the two barred coordinate derivatives are the coefficients of the barred differential of a smooth function.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): smoothness on the punctured open set is in the real coordinates of its two complex variables.

## Proof depends on


- [Bar Deriv Along eq zero of differentiable At](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-eq-zero-of-differentiabl.md): on $zw\ne0$ the first primitive minus the second is $1/(zw)$. This difference is holomorphic, so its barred differential vanishes and the two local forms agree.
- [Bar Deriv Along comm](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-comm.md): on either chart $\bar\partial\eta=0$ because the mixed barred derivatives of its smooth primitive commute.
- [Leibniz rule for Wirtinger derivatives](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-fun-mul.md): suppose $\bar\partial f=\eta$ and let $g=zf-\bar w/r$. On $z\ne0$, $g=z(f-\bar w/(zr))$ has zero barred differential by the product rule.
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md): $g$ is smooth throughout $U$, so its barred derivatives are continuous and vanish everywhere since $\{z\ne0\}$ is dense in $U$. The complex Cauchy–Riemann criterion then makes $g$ holomorphic on $U$.
- [Hartogs extension theorem](hartogs-extension.md): $\mathbb C^2$ and its complement of the singleton origin are connected, so $g$ extends holomorphically across the origin. On the axis $z=0$, however, $g(0,w)=-\bar w/|w|^2=-1/w$ for $w\ne0$. This is incompatible with continuity of the extension at the origin.
- [Holomorphy and the coordinate Cauchy–Riemann equations on an open set](../regularity-of-holomorphic-functions-of-several-v/holomorphy-and-the-coordinate-cauchy-riemann-equations-on-an-open-set.md)
- [The reciprocal on a punctured coordinate axis has no holomorphic extension to punctured complex two-space](reciprocal-obstruction-on-punctured-axis.md)

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=140), v4.5 (December 9, 2026), §4.4, Example 4.4.3 and its proof, printed p. 140; bidegree convention in Definition 4.4.1, p. 138, and Hartogs extension in §4.3, Theorem 4.3.1, pp. 135–136.
- Pinned Physlib: [Cauchy–Riemann in coordinates](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Mathematics/Calculus/Wirtinger/Coordinate.lean#L480-L490): for a real differentiable scalar function on a finite product of complex lines, vanishing of every barred coordinate derivative gives complex differentiability.
