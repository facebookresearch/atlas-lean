# Pointwise decay under relatively compact localization of a Rajchman state

Let $A$ be self-adjoint on a separable complex Hilbert space $H$ and $U(t)=e^{-itA}$. Suppose $K$ is linear on a domain containing $D(A)$ and $C=K(A-iI)^{-1}$ is a compact bounded operator on $H$. Take $x\in D(A)$ whose spectral measure $\mu_x$ is Rajchman, meaning that

$$\int_{\mathbb R}e^{-it\lambda}\,d\mu_x(\lambda)\longrightarrow0\qquad(t\to+\infty).$$

Then $\|KU(t)x\|\to0$ as $t\to+\infty$. If $K$ is bounded on all of $H$, the conclusion holds for every such $x\in H$, without the domain assumption. The limit is pointwise in time, not a Cesàro mean.

## Depends on

- [Compactness relative to a self-adjoint generator](../../spectral-theory/spectrum-of-self-adjoint-operators/time-averages-of-heisenberg-operators/compactness-relative-to-a-self-adjoint-generator.md): relative compactness is used here with resolvent parameter $i$.
- [The unitary exponential of a self-adjoint operator](../../spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md): the unitary group $U(t)=e^{-itA}$ of the self-adjoint $A$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the projection-valued measure of $A$, which gives the spectral measure $\mu_x$ of $x$.
- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): the hypothesis is decay of the diagonal coefficient $\langle x,U(t)x\rangle$.
- [Is Compact Operator iff mem topological Closure finite Rank Submodule](../finite-rank-closure/is-compact-operator-iff-mem-topological.md): compactness is imposed on the bounded product $C$, not on $K$ alone.

## Proof depends on

- [Riesz representation theorem for Hilbert spaces](../../../hilbert-spaces/riesz-representation-hilbert.md): let $V$ be the closed complex span of $U(s)x$, $s\in\mathbb R$. For each $w\in H$ the functional $v\mapsto\langle w,v\rangle$ restricted to $V$ is represented by some $w_0\in V$. On each test $U(s)x$ the coefficient reduces by unitarity to the diagonal test at $t-s$, hence tends to zero. The same holds for finite linear combinations.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): approximate $w_0$ in norm by those combinations. The test error is at most the approximation error times $\|x\|$, uniformly in $t$. Thus $U(t)x\rightharpoonup0$.
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../spectral-theory/spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md): in the real multiplication model for $A$, $U(t)$ is multiplication by $e^{-it\lambda}$, and the cutoff $E_N$ multiplies by $1_{[-N,N]}(\lambda)$. Put $B_N=(A-iI)E_N$, a bounded operator commuting with $U(t)$. Then $KU(t)E_Nx=C B_NU(t)x$. For $x\in D(A)$, $K U(t)(I-E_N)x=C U(t)(I-E_N)(A-iI)x$, with norm at most $\|C\|\|(I-E_N)(A-iI)x\|$. For merely $x\in H$ and bounded $K$, bound the tail instead by $\|K\|\|(I-E_N)x\|$. Both tails vanish as $N\to\infty$, uniformly in $t$, by square integrability in the multiplication model.
- [Bounded operators preserve weak convergence](../../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/tendsto-apply-of-forall-tendsto.md): for fixed $N$ and every sequence $t_j\to+\infty$, $B_N U(t_j)x$ remains weakly null.
- [Compact operators send weakly null sequences to norm null sequences](tendsto-apply-of-is-compact-operator-of-2.md): apply complete continuity to $C$ to get norm convergence to zero on the cutoff for every such time sequence. Thus the time limit is zero at fixed $N$; the uniform tail estimates pass it to the full orbit.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=167), AMS Graduate Studies in Mathematics 157 (2014), §5.2. The Rajchman localization limit is posed as an exercise in Problem 5.10, p. 155, for the projection onto the space in Problem 5.9. The domain and bounded-operator clauses are those of Theorem 5.7, p. 152, and relative compactness is (5.17), pp. 151–152. Formula (5.12), p. 150, identifies the diagonal test. The cutoff argument above verifies the claim for states in that space.
