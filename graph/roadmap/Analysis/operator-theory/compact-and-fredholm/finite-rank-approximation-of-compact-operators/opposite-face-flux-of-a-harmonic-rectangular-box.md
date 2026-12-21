# Best finite-rank approximation of the opposite-face harmonic flux in a box

Let $D=(0,a)\times(0,b)$, $a,b,c>0$, and let $L^2(D)$ be the real space of square-integrable real functions. A finite double-sine polynomial is a finite real linear combination of the functions $\sin(\pi mx/a)\sin(\pi ny/b)$ with integers $m,n\ge1$. For such $h$, on $D\times(0,c)$ solve $\Delta u=0$, with $u$ continuous on the closed box, Dirichlet value $h$ at $z=c$ and zero on the other five faces. Take the **inward** derivative at the opposite face, $Th=\partial_z u|_{z=0}$, the one-sided derivative in $z$ at $z=0$. Identifying both faces with $D$, this map extends uniquely to a positive compact operator on $L^2(D)$. Put $k_{mn}=\pi\sqrt{m^2/a^2+n^2/b^2}$ for integers $m,n\ge1$. Its singular values are the numbers

$$
 s_{mn}=\frac{k_{mn}}{\sinh(c k_{mn})},
$$

ordered with multiplicity as $s_1\ge s_2\ge\cdots>0$. The least operator-norm error among all linear maps of rank at most $N$ bounded on $L^2(D)$ is $s_{N+1}$, achieved by keeping the $N$ lowest horizontal wavenumbers (ties may be split). Its logarithmic rate is

$$
 \log s_j=-2c\sqrt{\frac{\pi j}{ab}}+\tfrac12\log j+O(1)\qquad (j\to\infty).
$$

No classical boundary trace at the top is asserted for arbitrary $L^2$ data.

## Depends on

- [Continuous derivatives up to the boundary](../../../potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Sine basis functions on $[0, 1]$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-basis-fun.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the operator acts on $L^2(D)$ for Lebesgue measure on $D$, with real scalars.
- [Positive operator on a real or complex inner product space](../../bounded-operators/positive-operator-hilbert.md): positivity of the extension is meant in this sense, symmetric with nonnegative quadratic form.
- [Singular value expansion of a compact operator](../ill-posed-problems-and-regularization/regularization-of-ill-posed-linear-equations/singular-value-expansion-of-a-compact-operator.md): the singular values are those of this expansion on the real Hilbert space $L^2(D)$.

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md)
- [Eckart–Young theorem in operator norm](../../eigenvalue-inequalities/eckart-young-best-rank-approx-operator-n.md)
- [Weak maximum principle for subharmonic functions](../../../potential-theory/maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-laplaci.md)

## Expansion

A good expansion links:

- The double-sine basis: the normalised products $\frac{2}{\sqrt{ab}}\sin(\pi mx/a)\sin(\pi ny/b)$, $m,n\ge1$, form an orthonormal basis of $L^2((0,a)\times(0,b))$.
- Separated harmonic functions in the box: a double-sine mode times $\sinh(k_{mn}z)/\sinh(k_{mn}c)$ is harmonic, vanishes on five faces and equals the mode at $z=c$ (Ivrii, §6.6.2, (6.6.12)–(6.6.19), pp. 237–238).
- Uniqueness for the Dirichlet problem for the Laplacian on a bounded open set, for solutions continuous on the closure.
- Diagonal operators: an operator diagonal in an orthonormal basis with positive weights tending to $0$ is positive and compact, and its singular values are the weights in decreasing order.
- Lattice points in a quarter disc: $\#\{(m,n): m,n\ge1,\ k_{mn}\le K\}=\frac{ab}{4\pi}K^2+O(K)$.
- [Compact operators are norm limits of finite-rank operators](exists-tendsto-finite-rank-approx.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=247), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.6.2, (6.6.12)–(6.6.19), printed pp. 237–238, for the setting: separation of variables for the Laplace equation in a box with data on two opposite faces, with double-sine modes and wavenumbers $\pi(m^2/a^2+n^2/b^2)^{1/2}$.

- N. R. Franco, *Measurability and continuity of parametric low-rank approximation in Hilbert spaces: linear operators and random variables*, Revista Matemática Complutense 39, 555–596, §2.1.1, Lemma 2.1, (4). For a compact Hilbert-space operator, the truncated singular expansion attains the least rank-$N$ operator-norm error, namely the next singular value.

The compact positive extension of this particular trace map, its singular values with multiplicities, and the logarithmic asymptotic rate are derived here.
