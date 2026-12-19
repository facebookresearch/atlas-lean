# One-ray criterion for equality of potentials

For $j=0,1$, let $A_j$ be a separated self-adjoint realization of $-u''+q_j u$ in $L^2(a,b)$, with real locally integrable potentials and regular left endpoint $a$. Both realizations have the same left condition $\cos\alpha\,u(a)-\sin\alpha\,u'(a)=0$. For each potential use the initial pairs $(\sin\alpha,\cos\alpha)$ and $(\cos\alpha,-\sin\alpha)$ for $s_j$ and $c_j$. Its Weyl coefficient $m_j(z)$ is chosen so that $c_j(z)+m_j(z)s_j(z)$ is square integrable near $b$ and satisfies the chosen right boundary condition there, if one is required.

Fix $d\in(a,b)$. Then $q_0=q_1$ almost everywhere on $(a,d)$ if and only if, along some nonreal ray $z=te^{i\theta}$, $t\to\infty$, one has

$$m_1(z)-m_0(z)=o\!\left(\exp[-2(d-a)\operatorname{Re}\sqrt{-z}]\right).$$

The square root has positive real part on that ray. The conclusion is local to the stated initial segment.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [High-energy comparison for the left fundamental pair](high-energy-comparison-for-the-left-fundamental-pair.md): the estimates control the growth of the entire comparison built from the two left-initial-value pairs; the common angle rotates the pairs by (9.76).
- [Locally uniform limits of holomorphic functions are holomorphic](../../../../complex-analysis/cauchy-theory/locally-uniform-limit-of-holomorphic.md): the Volterra partial sums for fixed initial data are polynomial in the spectral parameter and converge uniformly on compact parameter sets in the proof of Theorem 9.1; this gives the entire dependence used for the comparison function.
- [An entire function of sublinear growth is constant](../../../../complex-analysis/entire-functions/liouville-type-theorems/exists-const-of-differentiable-of-tendst.md): after the sector argument gives boundedness, dividing by the spectral variable gives sublinear growth; constancy and decay on the ray force the comparison to vanish.
- [Diagonal Green asymptotic at an interior cut](diagonal-green-asymptotic-at-an-interior-cut.md)
- [Weyl coefficient comparison at a non-Dirichlet cut](weyl-coefficient-comparison-at-a-non-dirichlet-cut.md)
- [Vanishing of the entire one-ray comparison](vanishing-of-the-entire-one-ray-comparison.md)
- [Potential recovery from the normalized left pair](potential-recovery-from-the-normalized-left-pair.md)

## Expansion


The diagonal Green estimate gives the cut comparison for a common non-Dirichlet angle. In the converse, the entire comparison vanishes by the sector argument for every common angle, and the normalized Wronskian then recovers the potentials almost everywhere. The remaining step is the forward Dirichlet implication: the individual cut remainders are bounded by a constant times $|\sqrt{-z}|e^{-2(d-a)\operatorname{Re}\sqrt{-z}}$, so the required little-$o$ bound needs additional cancellation in their difference.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=252), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.4, Theorem 9.21 and proof, pp. 240–241; normalization and square-root convention in (9.45), (9.54), (9.76), pp. 234–235, 238. The section fixes $p=r=1$; coefficient equality is understood for Lebesgue equivalence classes. See also Theorem 9.1, pp. 218–219, for entire dependence, (9.51) and (9.53), p. 235, for the Wronskian and conjugation convention, and the diagonal case of (9.81), p. 240.
