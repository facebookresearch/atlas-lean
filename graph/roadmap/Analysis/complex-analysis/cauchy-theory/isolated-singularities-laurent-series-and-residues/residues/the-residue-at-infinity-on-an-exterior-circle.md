# The residue at infinity on an exterior circle

Suppose $R>0$ and $f$ is holomorphic on $\{z\in\mathbb C:|z|>R\}$. Use the coordinate $w=1/z$ at infinity and define

$$\operatorname{Res}_\infty f=\operatorname{Res}_{w=0}\bigl(-w^{-2}f(1/w)\bigr).$$

For every $r>R$ one has

$$\operatorname{Res}_\infty f=-\frac1{2\pi i}\oint_{|z|=r} f(z)\,dz,$$

where the circle in the $z$-plane is traversed counterclockwise. In particular, if $f$ is holomorphic on $\mathbb C\setminus S$ for a finite set $S$ of isolated singularities, then

$$\operatorname{Res}_\infty f+\sum_{a\in S}\operatorname{Res}_a f=0.$$

This statement does not require the isolated singularities to be poles. The factor $-w^{-2}$ comes from transforming the differential $dz$, not just the argument of $f$.

## Depends on

- [Residue of a function at a point](../residue-theorem/residue.md): the residue in the definition is an ordinary residue at the finite point $w=0$.
- [Complex derivative at a point](../../cauchy-riemann-equations/complex-derivative.md): holomorphy is required on the exterior open set, not at the point at infinity.
- [Holomorphic function](../../cauchy-riemann-equations/holomorphic-function.md): $f$ is holomorphic on the open set $\{|z|>R\}$, and on $\mathbb C\setminus S$ in the second assertion.
- [Isolated singularity, removable singularity, pole and essential singularity](../isolated-singularities/isolated-singularity-and-its-types.md): the points of $S$ are isolated singularities of any type.
- [Complex integral along a piecewise smooth path](../../contour-integrals-and-antiderivatives/integral-on-a-piecewise-smooth-plane-path.md): the integral over the counterclockwise circle $|z|=r$.

## Proof depends on

- [The residue as a circle integral](../residue-theorem/residue-eq-circle-integral.md): the transformed function is holomorphic for $0<|w|<1/R$. Since $1/r<1/R$, its residue is its normalized integral on the positive circle $w=e^{it}/r$, $0\le t\le2\pi$.
- [Change of variables in a complex line integral](../../contour-integrals-and-antiderivatives/curve-integral-map-eq-comp-mul-deriv.md): on this circle the substitution $z=1/w$ gives $dz=-w^{-2}\,dw$. Its image $z=r e^{-it}$ traverses the original circle clockwise, producing the minus sign relative to the counterclockwise integral.
- [Residue theorem on a disc](../residue-theorem-closed-ball.md): choose $R>0$ large enough that $S$ lies in $|z|<R$, and then $r>R$. The normalized counterclockwise integral on $|z|=r$ is the sum of all finite residues. Combining the two integral identities proves the cancellation, also when $S$ is empty.

## Related topics

- [The residue does not depend on the holomorphic coordinate](residue-comp-mul-deriv.md): coordinate invariance at finite chart centers uses a holomorphic map with nonzero derivative at the center. Inversion is not such a map at zero; here it is used only along a punctured chart circle.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=136), v1.10 (November 5, 2026), §5.3, p. 136. The inversion-coordinate definition is given in Exercise 5.3.9; the circle integral and the cancellation including infinity are posed as an exercise in Exercise 5.3.9(a)–(b). The finite-singularity residue theorem used for the second assertion is Theorem 5.3.2, p. 132.
