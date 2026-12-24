# Divisors and boundary moduli on a circular annulus

Fix $0<r<1$ and let $A=\{r<|z|<1\}$. Prescribe a finite list of distinct points $a_1,\ldots,a_J\in A$ (possibly empty) with signed integer orders $m_j\ne0$: positive orders mean zeros, negative orders poles, and the list specifies the whole divisor in $A$. Prescribe positive smooth boundary moduli $b_r(\theta),b_1(\theta)$ on the two circles. Write $B_s=(2\pi)^{-1}\int_0^{2\pi}\log b_s(\theta)\,d\theta$ for $s=r,1$.

A meromorphic $F$ on $A$ with these orders and boundary moduli exists **if and only if**

$$k=\frac{B_1-B_r+\sum_j m_j\log|a_j|}{\log(1/r)}\ \in\mathbb Z.$$

Here prescribing the modulus means that $|F|$ extends continuously to each boundary circle with the prescribed value there; no boundary phase or extension of $F$ is assumed. When the test passes there is exactly one such $F$ up to a constant factor of modulus one. It is smooth and nonvanishing up to both boundary circles in collars free of divisor points. Traversing both circles counterclockwise, the inner winding about zero is $k$ and the outer winding is $k+\sum_jm_j$; here the winding of $F$ along a circle is the change of a continuous argument of its boundary values divided by $2\pi$. Thus the inner winding has the **opposite sign** if one uses positive boundary orientation for the annulus, which traverses the outer circle counterclockwise and the inner circle clockwise.

**Proper maps to the disk.** For a nonempty zero multiset $a_1,\ldots,a_N$ in $A$ (now repeated with multiplicity), a proper holomorphic map $F:A\to\mathbb D$ with precisely those zeros exists exactly when

$$\prod_{j=1}^N |a_j|=r^h\quad\text{for an integer }1\le h\le N-1.$$

Such a map is unique up to a rotation of its values. It has degree $N$, counting preimages with multiplicity, and its two boundary maps onto the unit circle are coverings of degrees $h$ on the inner boundary and $N-h$ on the outer, using positive boundary orientation on each. The total multiplicity of critical points in the open annulus is $N$. The smallest possible degree is two; a pair is admissible exactly when $|a_1a_2|=r$, including a double zero exactly at radius $\sqrt r$. All allocations $1\le h<N$ occur. No additional boundary-smoothness assumption is needed in the converse from properness.

## Expansion

A good expansion links:

- the [maximum modulus principle](../../maximum-modulus-principle.md);
- the separated harmonic modes $\rho^{\pm|n|}e^{in\theta}$, $1$ and $\log\rho$ of Laplace's equation in polar coordinates on an annulus (Ivrii, *Partial Differential Equations*, §6.4.1, (6.4.7)–(6.4.9), printed p. 227, and the remark opening printed p. 228);
- the solution of the Dirichlet problem on a circular annulus with smooth boundary data by a Fourier series in the angle;
- the existence of a holomorphic logarithm of a zero-free holomorphic function on a simply connected domain;
- the residue theorem for a cycle whose winding number is zero about every point outside the domain, applied to the two boundary circles of an annulus;
- the homotopy invariance of the winding of a nonvanishing function along a circle;
- the degree of a proper holomorphic map between plane domains.

## Depends on

- [Properness by compact inverse images](../../../proper-holomorphic-maps-from-products/proper-map-by-compact-preimages.md)
- [Winding number and null homology for a planar cycle](weights-and-signed-winding/null-homologous-plane-cycle.md)
- [Order of a meromorphic function at a point](../isolated-singularities/meromorphic-order-at.md)
- [Meromorphic function on a region](../isolated-singularities/meromorphic-function-on-a-region.md)
- [Holomorphic function](../../cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Harmonic conjugate](../../../../potential-theory/harmonic-functions-in-the-plane/harmonic-conjugate.md)
- [Argument principle on a piecewise-smooth Jordan contour](argument-principle-on-a-piecewise-smooth-jordan-contour.md)
- [Jensen's formula](../../../entire-functions/value-distribution-and-zeros/jensen-formula.md)
- [Fourier series of a square-integrable function converge in L²](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)
- [Circle averages of harmonic functions on an annulus](../../../../potential-theory/harmonic-functions-in-the-plane/exists-circle-average-eq-mul-log-add.md)
- [Strong maximum principle for harmonic functions](../../../../potential-theory/maximum-principle-for-harmonic-functions/eq-on-closure-of-is-max-on-harmonic-on-n.md)
- [Weak maximum principle for harmonic functions](../../../../potential-theory/maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.1, (6.4.7)–(6.4.9), printed p. 227, and the opening annulus remark on printed p. 228, for polar coordinates $z=\rho e^{i\theta}$ on an annulus, in which the boundary moduli $b_r(\theta),b_1(\theta)$ are given as functions of the angle.
- The main result is derived here; its proof is in the pull request description, which credits the sources it uses at the steps where it uses them.
