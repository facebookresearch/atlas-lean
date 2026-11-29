# Envelopes of moving tangent planes

Prescribe a plane along a curve rather than guessing a surface first. A plane that turns selects a line of contact: displacements along that line are perpendicular both to its normal and to the change of that normal. Short segments in these directions can fit together to make a sheet.

## Expansion

- For a smooth unit vector $n(t)$ in three-space with $n'(t)\ne0$, set $E(t)=n(t)^\perp$. As $h\to0$ through nonzero values, the direction lines $E(t)\cap E(t+h)$ tend to $L(t)=E(t)\cap n'(t)^\perp$, spanned by $n(t)\times n'(t)$.
- Let a smooth curve $c$ satisfy $c'\cdot n=0$ and $c'\cdot n'\ne0$. Take a bounded open interval $I$ with these data smooth and the hypotheses valid on a neighbourhood of its closure, and $c$ injective on the closure. For a smooth choice of unit direction $d$ of $L$, there is $\epsilon>0$ such that $(t,r)\mapsto c(t)+rd(t)$ embeds $I\times(-\epsilon,\epsilon)$ as a regular strip: the two velocities are independent along the central arc, including its ends.
- At fixed $t$ the entire short segment has the same affine tangent plane $c(t)+E(t)$. Indeed $d'\cdot n=-d\cdot n'=0$, so both velocities lie in $E(t)$. The Gauss map can be taken to be $n(t)$; its differential kills the ruling and the strip is locally isometric to plane domains.
- In particular, take $n$ from a smooth surface along an embedded arc satisfying the same transversality and interval conditions. Its envelope and the original surface have the same point and affine tangent plane at each parameter on that arc; the two surfaces need not coincide off it.

## Depends on

- [Ruling directions, tangent planes and local flatness](ruled-patches.md)

## Proof depends on

- [The local inverse theorem](../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Sources

- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=212), 12 January 2011, §4.5, Exercise 4.63, (4.50)–(4.52), and Remark 4.64, pp. 204–205, specialised to surfaces. The local metric conclusion uses Theorem 4.57(i), p. 203; it does not require a globally injective planar development.
