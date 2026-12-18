# Operator-norm convergence of Heisenberg averages for compact operators

Let $A$ be self-adjoint on a separable complex Hilbert space, $U(t)=e^{-itA}$ and $P_\lambda$ the orthogonal projection onto the eigenspace at $\lambda$. If $K$ is compact, then

$$
\lim_{T\to\infty}\left\|\frac1T\int_0^T U(t)^* K U(t)\,dt-\sum_{\lambda\in\sigma_{\mathrm p}(A)} P_\lambda K P_\lambda\right\|_{\rm op}=0.
$$

The sum is over distinct eigenvalues and converges in operator norm; it is zero on the continuous spectral subspace. The conclusion can fail in operator norm for bounded, relatively compact $K$, even when $A$ has compact resolvent. Here relative compactness means that $K(A-iI)^{-1}$ is compact.

## Depends on

- [Projection-valued measures on a Hilbert space](../../spectral-theory/projection-valued-measures.md): $P_\lambda$ is the spectral measure of the singleton. Distinct singletons have orthogonal ranges. For arbitrary bounded $K$, summing the compressed operators on any finite set of eigenvalues has norm at most $\|K\|$: square the norm on a vector and use orthogonality of the blocks.
- [The unitary exponential of a self-adjoint operator](../../spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md): each orbit of $U(t)$ is norm-continuous. Conjugating a rank-one operator $x\mapsto\langle v,x\rangle u$ replaces its two vectors by their images under $U(t)^*$, hence gives an operator-norm continuous integrand. Finite-rank approximation, uniformly in $t$ by unitarity, gives this continuity also for compact $K$.

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../spectral-theory/separable-unbounded-spectral-multiplication.md): in a multiplication representation on a finite measure space $(X,\mu)$ let the real coordinate of $A$ be $a(x)$. A finite-rank operator is a finite sum of rank-one kernels $k(x,y)=u(x)\overline{v(y)}$ and thus has a square-integrable kernel. Conjugation and averaging multiply its kernel by $m_T(a(x)-a(y))$, where $m_T(d)=T^{-1}\int_0^T e^{itd}\,dt$. This follows first for Riemann sums and then by bounded convergence in the squared kernel norm. The scalars have modulus at most one and tend to the indicator of $d=0$.
- [Operators determined by square-integrable kernels](../../integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md): dominated convergence with majorant $4|k|^2$ gives convergence in Hilbert–Schmidt norm, hence in operator norm, to the kernel $k\,1_{\{a(x)=a(y)\}}$. Up to product measure zero, the equality set is the union of the squares of the positive-measure fibers of $a$: by Fubini every other fiber has zero measure in the second variable. There are at most countably many positive-measure fibers, exactly those supporting eigenprojections. Their compressed kernels sum to the displayed kernel in square-integral norm, irrespective of ordering.
- [Compact operators are norm limits of finite-rank operators](exists-tendsto-finite-rank-approx.md): approximate compact $K$ in norm by finite-rank $F$. Time averaging is a contraction, as is each finite block sum. Since the block sums for $F$ are norm Cauchy, those for $K$ are norm Cauchy as well and their limits differ by at most $\|F-K\|$. The time-average error for $K$ is therefore at most $2\|F-K\|$ plus the time-average error for $F$.
- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-integration-against-a-pvm.md): for failure under relative compactness take orthogonal two-dimensional blocks indexed by $n\ge2$. Give $A$ eigenvalues $n,n+1/n$ in block $n$ on its maximal diagonal domain. Its resolvent is compact by truncation, since the two diagonal entries of the resolvent tend to zero. Let $K$ swap the two unit basis vectors in every block. It is bounded and relatively compact, with all its singleton compressions zero. Each averaged block is off-diagonal with conjugate entries $m_T(1/n)$ and $m_T(-1/n)$. For each fixed $T$ their moduli tend to one as $n\to\infty$, so the average has norm exactly one. Each fixed block does tend to zero as $T\to\infty$, which gives strong convergence by finite truncation and the uniform norm bound.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=166), AMS Graduate Studies in Mathematics 157 (2014), §5.2, (5.21)–(5.23), Theorem 5.9, printed pp. 153–154, and §6.3, (6.11)–(6.16), pp. 163–164. The theorem gives vectorwise convergence under relative compactness. Operator-norm convergence for compact $K$ and the shrinking-gap counterexample for relatively compact $K$ are deductions here.
