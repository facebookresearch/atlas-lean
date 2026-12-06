# The vector measure of an Lp functional

Let \(E\) be a real or complex Banach space, \(\mu\) a finite positive measure, \(1\le p<\infty\), and \(\Phi\) a continuous linear functional on Bochner \(L^p(\mu;E)\). On measurable sets, \(m_\Phi(A)(x)=\Phi(\mathbf1_A x)\) defines an \(E^*\)-valued measure of finite variation, absolutely continuous with respect to \(\mu\), with \(\lvert m_\Phi\rvert(\Omega)\le\lVert\Phi\rVert\mu(\Omega)^{1/p}\). Set its value to zero on nonmeasurable sets.

## Proof outline

The indicator norm formula gives boundedness of \(m_\Phi(A)\), null-set vanishing, and the bound \(\lVert\Phi\rVert\mu(R)^{1/p}\) on the dual norm of the additivity remainder for the tail union \(R\). This bound tends to zero for a disjoint sequence. On a finite partition choose approximately norming unit-ball vectors, multiplying each by a sign or unit phase so its scalar mass is nonnegative real. Putting these vectors on the partition pieces gives a single simple test with \(L^p\) norm at most \(\mu(\Omega)^{1/p}\). Taking the supremum proves the variation estimate.

## Depends on

- [Continuous dual of a topological module](../../../../../../Topology/topological-modules/dual-space.md)
- [Finite variation of a vector measure](../../../../../../MeasureTheory/signed-vector-measures/banach-valued-vector-measures/measure-variation/finite-variation.md)
- [The space $L^p$ of a measure](../../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [The Lp norm of a constant on a measurable set](indicator-lp-norm.md)
- [Variation bounds every vector mass](../../../../../../MeasureTheory/signed-vector-measures/banach-valued-vector-measures/measure-variation/variation-mass-bound.md)
- [The continuous dual of a normed space is Banach](../../../../duality-and-weak-topologies/james-compactness-support/duality/continuous-dual-completeness.md)
- [Variation is the least positive norm control](../../../../../../MeasureTheory/signed-vector-measures/banach-valued-vector-measures/measure-variation/variation-minimal-control.md)

## Sources

- M. Florencio, P. J. Paúl and C. Sáez, [*Duals of vectorvalued Köthe function spaces*](https://doi.org/10.1017/S0305004100070845), Math. Proc. Cambridge Philos. Soc. 112 (1992), 165–174, §3, proof of Theorem 1, pp. 167–168, for the indicator construction, the uniform bound on the additivity remainder, and the modulus-one partition test. In the finite-measure \(L^p\) case the indicator norm formula gives the bounds above.
