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

- [Infinitesimal generator of a one-parameter unitary group](generator-of-a-one-parameter-unitary-group.md)
- [Uniqueness for the abstract Schrödinger initial value problem](unique-solution-of-the-abstract-schrodinger-equation.md)
- [Stone–Weierstrass theorem for star subalgebras](../../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)

## Expansion

A good expansion links:

- A page stating that, for $s,t>0$ with $s/t$ irrational, the subgroup $\{ms+nt:m,n\in\mathbb Z\}$ is dense in $\mathbb R$.
- A page stating that a bounded operator commuting with $U(s)$ and $U(t)$ commutes with $U(r)$ for every $r$ in the closure of $\{ms+nt:m,n\in\mathbb Z\}$.
- A page stating that a bounded operator $B$ commutes with every $U(r)$ if and only if $B D(A)\subseteq D(A)$ and $ABx=BAx$ for every $x\in D(A)$.
- A page stating that, if $\sigma(A)$ lies in an interval of length less than $2\pi/t$, then $A$ is bounded and is an operator-norm limit of polynomials in $U(t)$ and $U(t)^{-1}$.
- A page giving the diagonal $2\times2$ examples that show the strict bound $2\pi/t$ and the irrationality of $s/t$ cannot be dropped.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), AMS Graduate Studies in Mathematics 157 (2014), §5.1, Theorem 5.1, pp. 145–146, for the setting: the unitary group $U(t)=e^{-itA}$ of a self-adjoint operator $A$, with its sign convention.

- G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., §4.2, Lemma 4.5, (4.23), p. 136, and Lemma 4.9, (4.25), p. 137. Together they identify commutation on the domain with commutation with the unitary group at every time (conditions 2 and 3).

The test at two incommensurate times, the single-sample criterion and the two examples are derived here.
