# Second derivatives of normalized Herglotz integrals

For a Borel probability measure $\mu$ on the unit circle, let

$$
 C(z)=\int\frac{\zeta+z}{\zeta-z}\,d\mu(\zeta),\qquad |z|<1.
$$

Fix $0<r<1$ and prescribe $C(r)=c$, $C'(r)=d$, with $\operatorname{Re}c>0$. To describe every possible $C''(r)$ put $s=(c-1)/(c+1)$, $b=2d/(c+1)^2$ and $a=s/r$. There is no such integral if $|a|>1$. If $|a|=1$, it exists exactly when $b=a$; the only function is $C(z)=(1+az)/(1-az)$, so $C''(r)=4a^2/(1-s)^3$.

In the remaining case $|a|<1$, put $A=1-|a|^2$, $R=1-r^2$, and $v=R(b-a)/(rA)$. The data are feasible exactly when $|v|\le1$. For feasible data the set of second derivatives is the full **closed** disk parametrized by

$$
 C''(r)=\frac{4b^2}{(1-s)^3}+\frac{4A}{R^2(1-s)^2}\left(v-r\bar a v^2+r(1-|v|^2)\tau\right),\qquad |\tau|\le1.
$$

In particular its radius is $4rA(1-|v|^2)/(R^2|1-s|^2)$. If $|v|<1$, every boundary point is attained by a unique function $C$ of this form (not just approached). If $|v|=1$, the disk collapses to a point and $c,d$ determine $C$ on the whole disk.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Herglotz Integral](../../../potential-theory/poisson-integral-formula-on-a-disc/herglotz-integral.md)

## Proof depends on

- [Blaschke factors](../../analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-factor.md)
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Schwarz lemma: a holomorphic map f of the unit disc into itself with f(0) = 0 satisfies |f(z)| ≤ |z| for every z in the disc](schwarz-lemma.md)
- [Schwarz–Pick lemma, derivative form](norm-deriv-div-one-sub-sq-le-of-maps-to.md)
- [Schwarz–Pick lemma](schwarz-pick.md)
- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../cauchy-theory/maximum-modulus-principle.md)

## Expansion

A good expansion links:

- Herglotz representation: a holomorphic function on the disk with nonnegative real part and value $1$ at $0$ is $C$ for some Borel probability measure $\mu$; no page yet. Related: [Herglotz Integral](../../../potential-theory/poisson-integral-formula-on-a-disc/herglotz-integral.md).
- The Cayley correspondence $C\mapsto(C-1)/(C+1)$ between these functions and holomorphic self-maps of the disk fixing $0$, with the resulting formulas for the first two derivatives at $r$; no page yet.
- [Schwarz lemma](schwarz-lemma.md), in the factored form $f(z)=zg(z)$ with $|g|\le1$, and its equality case; the factored form has no page yet.
- [Schwarz–Pick lemma](schwarz-pick.md) and [Schwarz–Pick lemma, derivative form](norm-deriv-div-one-sub-sq-le-of-maps-to.md), with the disk automorphisms $z\mapsto(z-p)/(1-\bar pz)$ and their derivatives at $0$ and $p$: [Extension of a disc automorphism to the closed disc](../injective-holomorphic-maps/extension-of-a-disc-automorphism-to-the-closed-disc.md).
- One step of the Schur algorithm: holomorphic $g$ with $|g|\le1$, $g(r)=a$, $|a|<1$ and prescribed $g'(r)$ correspond to holomorphic $k$ with $|k|\le1$ and $k(0)=v$; no page yet.
- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../cauchy-theory/maximum-modulus-principle.md).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=132), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.4, Theorem 3.19, (3.92)–(3.93), printed pp. 120–121, for Herglotz integrals of finite measures on the unit circle. The main result is derived here.
