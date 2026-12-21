# Periods of a nonconstant meromorphic function

Let $f$ be nonconstant and meromorphic on all of $\mathbb C$. Regard each pole as having value $\infty$. The full set of translation periods of $f$ is

$$
P_f=\{w\in\mathbb C : f(z+w)=f(z)\text{ for every }z\in\mathbb C\}.
$$

Then $P_f$ is a discrete additive subgroup of $\mathbb C$. In particular, there is a number $\delta>0$ such that every $w\in P_f\setminus\{0\}$ satisfies $|w|\ge\delta$. This does not assume that $f$ has any nonzero period or that it is doubly periodic.

## Depends on

- [Meromorphic function on a region](../../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/meromorphic-function-on-a-region.md)
- [Meromorphic map to the projective line](../../../../AlgebraicGeometry/algebraic-curves/stable-curves-and-their-moduli/moduli-of-curves/hurwitz-and-topological-recursion/is-meromorphic-map.md): the value at a pole is infinity and elsewhere the ordinary holomorphic value is used.
- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md): for addition the subgroup conditions are membership of zero and closure under sums and negatives.

## Proof depends on

- [Finitely many zeros and poles in a closed parallelogram](../steps-towards-the-argument-principle-for-ellipti/finite-closed-parallelogram-inter-order.md): for any nonpole $z_0$, each period $w$ gives a zero $z_0+w$ of the difference $f-f(z_0)$; when $w$ ranges over a bounded set, all such zeros fit in one closed square, so there are only finitely many.

## Sources

- Pinned Mathlib: [finite meromorphic order on a preconnected set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Meromorphic/Order.lean#L808-L814), applied to the difference from a finite value of the nonconstant function.
- David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008, [§9.1](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S9_0708.pdf#page=4), Corollary 9.4 and its proof, printed pp. 89–90; definition of a period on p. 88, and Proposition 9.3 on p. 89 for the finiteness step.
- Pinned Mathlib: [addition of periods](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Periodic.lean#L95) and [negation of a period](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Periodic.lean#L104) give the subgroup operations for an everywhere-defined map, including the sphere-valued representation used here.

## Related topics

- [Classification of discrete additive subgroups of the plane](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/discrete-symmetry/discrete-groups-of-plane-isometries/discrete-subgroup-r2-classification.md): once discreteness is known, the plane classification gives the trivial, cyclic and rank-two possibilities.
- [Lattice-periodic functions](../is-lattice-periodic.md): in contrast to periodicity for a specified pair of independent periods, the subgroup here consists of every translating period.
- [The period lattice is discrete](../../../complex-analysis/several-complex-variables/period-lattices-in-complex-vector-spaces/discrete-topology-period-lattice.md): discreteness for a lattice given by period matrices starts from generators, not from periods of an arbitrary function.
