# The Cauchy–Pompeiu identity after disc excision

**Lemma (Lebl, §4.6.2, proof of Theorem 4.6.3, p. 115).** Let $\Gamma$ be a finite integer chain of piecewise $C^1$ paths equivalent, by integration against continuous functions, to an integer combination of closed paths. Require nonzero velocity on each smooth piece, including at its one-sided endpoints, and winding number zero or one at every point off the trace. Let $U$ be the set of points off the trace where its winding number is one. Suppose $f$ is complex-valued and real $C^1$ on a neighborhood of $U\cup\operatorname{trace}(\Gamma)$. Fix $z\in U$ and choose $r>0$ small enough that the closed disc $\overline{D_r(z)}=\{\zeta:|\zeta-z|\le r\}$ lies in $U$. Write $C_r$ for its counterclockwise boundary circle. Then

$$
\int_\Gamma \frac{f(\zeta)}{\zeta-z}\,d\zeta-\int_{C_r}\frac{f(\zeta)}{\zeta-z}\,d\zeta
=2i\int_{U\setminus\overline{D_r(z)}}\frac{(\partial f/\partial\bar\zeta)(\zeta)}{\zeta-z}\,dA(\zeta).
$$

Here $\partial f/\partial\bar\zeta$ is the barred Wirtinger derivative and $dA$ is planar area.

## Depends on

- [Plane cycle and its regularity conditions](green-identities-on-the-winding-one-region-of-a-cycle.md): the paths are regular up to their one-sided endpoints and equivalence is tested by integration against continuous functions.
- [Cauchy-type integral of a continuous density](../winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md): integration on the difference of two cycles subtracts their contour integrals.
- [The Wirtinger derivative with respect to z̄](../../several-complex-variables/hartogs-extension-theorem/bar-deriv.md): defines the derivative in the area integrand.

## Proof depends on

- [Winding number of a circle around an exterior point](../winding-numbers-of-closed-piecewise-c1-paths/winding-number-circle-path-of-not-mem-cl.md): the circle index is zero outside the closed disc and one inside, with the interior value given in Lebl’s Exercise 4.1.6. Thus $\Gamma-C_r$ has index zero inside the disc and the original index outside the closed disc. Its winding-one region is $U\setminus\overline{D_r(z)}$.
- [Green’s identities on the winding-one region of a plane cycle](green-identities-on-the-winding-one-region-of-a-cycle.md): apply the $d\zeta$ identity to $\Gamma-C_r$ with density $f(\zeta)/(\zeta-z)$, which is real $C^1$ on a neighborhood of the excised region and both contours.
- [Leibniz rule for Wirtinger derivatives](../../several-complex-variables/wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-fun-mul.md): only $f$ contributes to the barred derivative, since $1/(\zeta-z)$ is holomorphic away from $z$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=115), v1.10 (November 5, 2026), §4.6.2, proof of Theorem 4.6.3, printed pp. 115–116: the excision identity is displayed on p. 115, and the holomorphic-factor step is explained on p. 116.
- Lebl, [§4.6.1, Theorem 4.6.1](https://www.jirka.org/ca/ca.pdf#page=114), printed p. 114: Green’s identity for cycles of index zero or one, in Wirtinger form.
- Lebl, [§4.1, Definition 4.1.1](https://www.jirka.org/ca/ca.pdf#page=94), printed p. 94: the winding number is the normalized contour integral; [Exercise 4.1.6](https://www.jirka.org/ca/ca.pdf#page=96), printed p. 96, gives the circle’s two index values.
