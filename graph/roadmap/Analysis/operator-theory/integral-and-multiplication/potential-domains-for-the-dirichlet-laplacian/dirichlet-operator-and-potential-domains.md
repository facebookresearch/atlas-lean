# Dirichlet operator and potential domains on the unit interval

In $H=L^2((0,1),dx;\mathbb C)$, the Dirichlet Laplacian acts as $Au=-u''$ on the domain

$$D(A)=\{u\in H^2(0,1):u(0)=u(1)=0\}.$$

Here $H^k(0,1)$ uses weak derivatives through order $k$ in $L^2$, and endpoint values use the continuous representative. For a real measurable potential $q$ finite almost everywhere, the maximal multiplication operator is $M_q u=qu$ on

$$D(M_q)=\{u\in H:qu\in H\}.$$

The operator sum $A+M_q$ has domain $D(A)\cap D(M_q)$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Weak derivative of order `m` on a set](../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=170), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.1, example after Lemma 6.2, p. 158; §6.5, opening example, p. 174; §2.2, operator sums and the multiplication domain (2.15), p. 66.

## Related topics

- [Multiplication operator on $L^2$](../multiplication-operators-on-l/lp-mul-clm.md): this bounded operator acts everywhere for an essentially bounded multiplier; the maximal domain above also allows unbounded potentials.
- [Green's kernel of the Dirichlet Laplacian on $(0, 1)$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/greens-kernel.md): the integral kernel describes the inverse boundary-value problem, not the domain of a potential.
