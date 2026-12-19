# Sum of residues in an elliptic fundamental region

Let $f$ be a nonconstant meromorphic function on $\mathbb C$ having two periods linearly independent over $\mathbb R$, and let $\Lambda$ be its full lattice of periods. A fundamental region $X$ for $\Lambda$ means a connected subset of $\mathbb C$ containing exactly one representative of each coset of $\Lambda$. For any such $X$, the residues of $f$ at the poles represented in $X$ satisfy

$$
\sum_{\substack{a\in X\\a\text{ a pole of }f}}\operatorname{Res}_{z=a} f(z)=0.
$$

Each pole in $X$ contributes its residue once, not its residue multiplied by its pole order. No pole-free-boundary assumption is imposed on $X$.

## Depends on

- [Meromorphic function on a region](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/meromorphic-function-on-a-region.md)
- [Elliptic functions](../is-elliptic-function.md): elliptic here means meromorphic and doubly periodic, with nonconstancy also assumed.
- [Lattice-periodic functions](../is-lattice-periodic.md): each lattice element is a period; the full period group is $\Lambda$ under the hypothesis here.
- [Fundamental parallelogram](../fundamental-parallelograms-of-complex-lattices/fundamental-parallelogram.md): a half-open period parallelogram is the standard example of a fundamental region.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): the representative set is connected.
- [Residue of a function at a point](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/residue.md): the local residue at a pole.

## Proof depends on

- [The translates of a fundamental parallelogram tile the plane](../fundamental-parallelograms-of-complex-lattices/exists-unique-sub-mem-fundamental-parall.md): a half-open parallelogram contains one representative per period coset.
- [Finitely many poles in a fundamental parallelogram](pole-set-in-fundamental-parallelogram-fi.md): only finitely many pole representatives occur.
- [Opposite sides of the period parallelogram of a period pair cancel](../steps-towards-the-argument-principle-for-ellipti/parallelogram-boundary-integral-eq-zero-2.md): periodicity cancels the integrals on opposite sides when the boundary avoids poles.
- [The boundary of a positively oriented parallelogram winds once around its interior](../the-argument-principle-for-a-parallelogram/winding-number-parallelogram-path.md): a positively oriented period parallelogram winds once about its interior.
- [Residue theorem for a simple closed curve](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu-2.md): the boundary integral computes the sum over the poles inside it.
- [Translation invariance of the residue](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residues/residue-comp-add-const.md): translation identifies the residues when representatives or the period cell are changed.

## Expansion

Attach the choice of a translated parallelogram with no poles on its boundary used in §9.2, Proposition 9.6, printed pp. 91–92.

## Sources

- David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008, [§9.2](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S9_0708.pdf#page=6), Proposition 9.6, printed pp. 91–92, including the boundary-pole argument; for a fundamental region see §9.1, p. 90.

## Related topics

- [The divisor of an elliptic function has degree zero](../abel-s-theorem-on-a-complex-torus/sum-eq-zero-of-meromorphic-order-at-eq.md): degree zero of the divisor concerns signed orders, not the residues summed here.
