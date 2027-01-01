# Two incommensurate times test commutation with a unitary evolution

Let $A$ be self-adjoint, with domain $D(A)$, on a separable complex Hilbert space $H$, let $U(t)=e^{-itA}$ for real $t$ by spectral calculus, and let $B$ be a bounded linear operator on $H$. For $s,t>0$ with $s/t$ irrational, the following are equivalent:

1. $B$ commutes with both $U(s)$ and $U(t)$.
2. $B$ commutes with $U(r)$ for every real $r$.
3. $B D(A)\subseteq D(A)$ and $ABx=BAx$ for every $x\in D(A)$.

For one fixed sample $t>0$, if the spectrum of $A$ lies in an interval of length strictly less than $2\pi/t$, then commutation of $B$ with $U(t)$ alone implies conditions 2 and 3. The strict bound cannot be replaced by a non-strict bound in general. Without a spectral restriction, two times with rational ratio need not suffice either.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [The unitary exponential of a self-adjoint operator](unitary-exponential-and-its-domain.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [The unitary exponential of a self-adjoint operator](unitary-exponential-and-its-domain.md): strong continuity of $U$, the domain test by difference quotients, and $U(r)D(A)=D(A)$ with $AU(r)=U(r)A$ there.
- [Uniqueness for the abstract Schrödinger initial value problem](unique-solution-of-the-abstract-schrodinger-equation.md): uniqueness of $D(A)$-valued solutions of $iu'=Au$.
- [Infinite additive order detects density](../../../../../Dynamics/topological-symbolic-dynamics/actions-orbits-and-limit-sets/dense-rotations-of-a-circle/infinite-additive-order-detects-density.md): multiples of a point of infinite order are dense on a circle.
- [The spectrum of a self-adjoint operator from its interval projections](../../spectrum-of-self-adjoint-operators/the-spectrum-from-projections-of-open-intervals.md): the spectral measure has full mass on the spectrum, and the resolvent set.
- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): the domain and truncation rule for spectral integrals of unbounded functions.
- [Supremum-norm bound for spectral integration](../../spectral-measures-and-integrals/integral/norm-spectral-integral-le.md): the supremum-norm bound for spectral integrals.
- [Unital star homomorphism of bounded spectral integration](../../spectral-measures-and-integrals/integral-representation/spectral-integral-star-alg-hom.md): bounded spectral calculus is a star homomorphism.
- [Commute Exp Normal](../../../../operator-algebras/banach-algebras-and-functional-calculus/commute-exp-iff-of-spectrum-im-subset.md): commutation with the exponential of a normal operator whose imaginary part has spectrum in $(-\pi,\pi)$.
- The quotient map $\mathbb R\to\mathbb R/t\mathbb Z$ is open (the library declaration `QuotientAddGroup.isOpenMap_coe`).

## Expansion

- Check the setting, the unitary group $U(t)=e^{-itA}$ and its sign convention, against Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., §5.1, Theorem 5.1, pp. 145–146.
- Check the equivalence of conditions 2 and 3 against Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., §4.2, Lemma 4.5, (4.23), p. 136, and Lemma 4.9, (4.25), p. 137.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), AMS Graduate Studies in Mathematics 157 (2014), §5.1, Theorem 5.1, pp. 145–146, for the setting: the unitary group $U(t)=e^{-itA}$ of a self-adjoint operator $A$, with its sign convention.

- G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., §4.2, Lemma 4.5, (4.23), p. 136, and Lemma 4.9, (4.25), p. 137. Together they identify commutation on the domain with commutation with the unitary group at every time (conditions 2 and 3).

The test at two incommensurate times, the single-sample criterion and the two examples are derived here.
