# Degree lower bound for a nonconstant elliptic function

Let $f$ be a nonconstant meromorphic function on $\mathbb C$ having two periods linearly independent over $\mathbb R$, and let $\Lambda$ be its full lattice of periods. A fundamental region $X$ for $\Lambda$ means a connected subset of $\mathbb C$ containing exactly one representative of each coset of $\Lambda$. The degree of $f$ is the sum of the pole orders in $X$, counting each pole with its multiplicity. Every such function satisfies

$$
\deg(f)\ge2.
$$

The bound counts multiplicities, not distinct pole locations.

## Depends on

- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md)
- [Meromorphic function on a region](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/meromorphic-function-on-a-region.md)
- [Elliptic functions](../is-elliptic-function.md): elliptic here means meromorphic and doubly periodic, with nonconstancy also assumed.
- [Lattice-periodic functions](../is-lattice-periodic.md): each lattice element is a period; the full period group is $\Lambda$ under the hypothesis here.
- [Fundamental parallelogram](../fundamental-parallelograms-of-complex-lattices/fundamental-parallelogram.md): a half-open period parallelogram is the standard example of a fundamental region.
- [Elliptic order](elliptic-order.md): the elliptic order is the sum of pole multiplicities in a period cell.
- [Pole multiplicity](pole-multiplicity.md): a pole of order $m$ contributes $m$.

## Proof depends on

- [Sum of residues in an elliptic fundamental region](sum-of-residues-in-an-elliptic-fundamental-region.md): a single pole representative cannot have a nonzero total residue.
- [The normal form of a pole-free elliptic function is constant](../elliptic-functions-without-poles-are-constant.md): a pole-free elliptic function would be constant, excluding degree zero.
- [Circle integrals of functions with simple poles](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/circle-integral-eq-sum-residue-of-simple.md): at a simple pole $a$, write $f(z)=u(z)/(z-a)$ with $u$ holomorphic and $u(a)\ne0$. Subtracting $u(a)/(z-a)$ leaves a holomorphic remainder, so on a small circle the normalized integral is $u(a)\ne0$.
- [The residue as a circle integral](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/residue-eq-circle-integral.md): the normalized circle integral computing that coefficient is the residue.

## Sources

- David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008, [§9.2](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S9_0708.pdf#page=8), degree definition and Corollary 9.9, printed p. 93; the nonconstant convention is in §9.1, p. 90.
