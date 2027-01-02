# Sum of residues in an elliptic fundamental region

Let $f$ be a nonconstant meromorphic function on $\mathbb C$ with two periods linearly independent over $\mathbb R$, and let $\Lambda$ be its full lattice of periods. A fundamental region for $\Lambda$ is a connected set $X\subseteq\mathbb C$ that meets each coset $z+\Lambda$ in exactly one point.

For every such $X$, the sum of the residues of $f$ at its poles in $X$ is zero:

$$
\sum_{\substack{a\in X\\a\text{ a pole of }f}}\operatorname{Res}_{z=a} f(z)=0.
$$

Count each pole in $X$ once, irrespective of its order. The boundary of $X$ need not be free of poles.

## Depends on

- [Meromorphic function on a region](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/meromorphic-function-on-a-region.md): $f$ is holomorphic away from its poles.
- [Elliptic functions](../is-elliptic-function.md): nonconstancy is also assumed here.
- [Lattice-periodic functions](../is-lattice-periodic.md): the periods are exactly the elements of $\Lambda$.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): $X$ is connected in the subspace topology.
- [Residue of a function at a point](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/residue.md)

## Proof depends on

- [The periods of a period pair span a nondegenerate parallelogram](../the-argument-principle-for-a-parallelogram/im-div-ne-zero.md): order a basis $\omega_1,\omega_2$ of $\Lambda$ so that $\operatorname{Im}(\omega_2/\omega_1)>0$.
- [A period parallelogram with pole-free boundary](period-parallelogram-with-pole-free-boundary.md): choose the contour independently of $X$.
- [The boundary path of a parallelogram is piecewise $C^1$](../the-argument-principle-for-a-parallelogram/is-piecewise-c1-parallelogram-path.md)
- [The inside of the boundary of a parallelogram](../the-argument-principle-for-a-parallelogram/inside-range-parallelogram-path.md): the inside is the open parallelogram.
- [The boundary of a positively oriented parallelogram winds once around its interior](../the-argument-principle-for-a-parallelogram/winding-number-parallelogram-path.md)
- [Residue theorem for a simple closed curve](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu-2.md): the integral divided by $2\pi i$ gives the sum of the residues inside.
- [Curve integral of a continuous function along the boundary of a parallelogram](../the-argument-principle-for-a-parallelogram/curve-integral-parallelogram-path-of-con.md): $f$ is continuous on the chosen contour, so its integral splits into the four side integrals.
- [Opposite sides of the period parallelogram of a period pair cancel](../steps-towards-the-argument-principle-for-ellipti/parallelogram-boundary-integral-eq-zero-2.md): the integral is zero by periodicity.
- [Fundamental parallelogram](../fundamental-parallelograms-of-complex-lattices/fundamental-parallelogram.md): the half-open cell and its interior contain the same poles since none lies on the sides.
- [The translates of a fundamental parallelogram tile the plane](../fundamental-parallelograms-of-complex-lattices/exists-unique-sub-mem-fundamental-parall.md): match representatives in this cell with those in $X$ by period class.
- [The order of a periodic function is periodic](../values-of-the-weierstrass-function/meromorphic-order-at-add.md): this correspondence takes poles to poles in both directions.
- [Finitely many poles in a fundamental parallelogram](pole-set-in-fundamental-parallelogram-fi.md): the sums are finite.
- [Translation invariance of the residue](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residues/residue-comp-add-const.md): corresponding poles have the same residue.

## Sources

- David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008, [§9.2](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S9_0708.pdf#page=6), Proposition 9.6, printed pp. 91–92 (not read; unverified); for a fundamental region, §9.1, printed p. 90 (not read; unverified).

## Related topics

- [Residue theorem for a curve winding once around its inside](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu.md): the winding number condition suffices without a separate simplicity hypothesis.
- [The divisor of an elliptic function has degree zero](../abel-s-theorem-on-a-complex-torus/sum-eq-zero-of-meromorphic-order-at-eq.md): the summands there are signed orders, not residues.
