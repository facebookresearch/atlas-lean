# Strong calculus for all bounded continuous functions

Let $A$ be self-adjoint on a separable complex Hilbert space $H$. Let $A_n$ be self-adjoint on closed subspaces $H_n\subseteq H$, whose orthogonal projections $P_n$ converge strongly to $I$. Interpret $f(A_n)P_n$ as an operator into $H$ by the subspace inclusion. Suppose $(A_n-iI)^{-1}P_n x\to (A-iI)^{-1}x$ for every $x\in H$. Let $K$ be the closed spectral envelope of $A$ and all the $A_n$. For **every** bounded continuous $f:K\to\mathbb C$,

$$f(A_n)P_n x\longrightarrow f(A)x\qquad(x\in H).$$

Here convergence is in the norm of $H$ for each fixed vector. Unlike the operator-norm result, no limit of $f$ at either end of the real line is assumed.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Strong operator convergence characterized by weak operator convergence](../../../bounded-operators/tendsto-apply-iff-tendsto-inner-and-tend.md)
- [Spectral integration against a projection-valued measure](../../spectral-integration-against-a-pvm.md)
- [Projection-valued measures on a Hilbert space](../../projection-valued-measures.md)

## Proof depends on

- [Stone–Weierstrass theorem for star subalgebras](../../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md): apply the same scalar approximation on the compactification, now in the strong topology. Constants act as $P_n$ on the approximating spaces. The embedded resolvents are normal; their adjoints converge weakly by pairing, and strongly since normality gives $\|R_n^*x\|=\|R_nx\|\to\|R^*x\|$. Products of these uniformly bounded strongly convergent factors converge strongly.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): choose continuous cutoffs $0\le\chi_m\le1$, compactly supported and equal to one on $[-m,m]$. For the limiting spectral measure of $x$, dominated convergence gives $\|(I-\chi_m(A))x\|\to0$. First choose $m$ for this vector, then send $n$ to infinity at fixed $m$.
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../separable-unbounded-spectral-multiplication.md): the bounded spectral calculus gives $\|f(A_n)\|\le\sup_K|f|$. Apply compactified-function convergence to $\chi_m$ and $f\chi_m$: the tail for the approximant is bounded by $\sup_K|f|$ times $\|(P_n-\chi_m(A_n)P_n)x\|$, which at fixed $m$ tends to the corresponding tail for $A$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=191), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.6, subspace convention after (6.49) and the strong-resolvent part of Theorem 6.31, pp. 179–180; spectral dominated convergence in Theorem 3.1, pp. 102–103. The tests on the closed spectral envelope restrict to bounded continuous functions on the common spectral set.
