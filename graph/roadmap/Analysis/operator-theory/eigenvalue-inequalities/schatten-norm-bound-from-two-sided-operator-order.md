# A two-sided operator order bound controls the Schatten norm

Let $1\le p<\infty$ and let $A,B$ be bounded self-adjoint operators on a separable complex Hilbert space $H$. If $-B\le A\le B$ in quadratic-form order, then

$$\|A\|_p\le\|B\|_p.$$

Here $\|T\|_p=(\sum_j s_j(T)^p)^{1/p}$ for compact $T$, where the positive singular values are the square roots of the nonzero eigenvalues of $T^*T$, with multiplicity. Use $+\infty$ for noncompact operators or divergent sums. In particular, if $B$ belongs to the Schatten $p$-class, then so does $A$. No commutation between the two operators is assumed.

## Depends on

- [Positive operator on a real or complex inner product space](../bounded-operators/operators-on-hilbert-space/positive-operators-on-hilbert-spaces/positive-operator-hilbert.md): the order hypothesis means $\langle v,Bv\rangle\ge |\langle v,Av\rangle|$ for every $v$, so $B$ is positive.
- [Adjoint of a bounded operator between Hilbert spaces](../bounded-operators/operators-on-hilbert-space/adjoints-of-bounded-operators/hilbert-adjoint-operator.md): self-adjoint means equal to the bounded Hilbert adjoint.
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): the Hilbert norm topology has a countable dense subset.

## Proof depends on

- [Spectral theorem for compact normal operators](../spectral-theory/compact-normal-hilbert-basis.md): only $\|B\|_p<\infty$ needs proof. Choose a full orthonormal eigenbasis $(v_j)$ for the compact positive $B$, with eigenvalues $b_j\ge0$. For $\delta>0$, let $E$ be the finite span of the eigenvectors with $b_j>\delta$. For $v\perp E$ one has $|\langle v,Av\rangle|\le\delta\|v\|^2$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): the spectral subspace of $A$ on $(\delta,\infty)$ meets $E^\perp$ only at zero: any nonzero vector in it has quadratic form strictly above $\delta\|v\|^2$. Its dimension is therefore at most $\dim E$ by projection into $E$. Apply the same argument to $-A$. Cutting $A$ down to $\{|\lambda|>\delta\}$ now gives a finite-rank operator within $\delta$ of $A$ in norm. The image of the unit ball under $A$ is thus totally bounded (use finite nets for the bounded finite-dimensional images), proving compactness.
- [Jensen's inequality](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md): now choose a full eigenbasis $(e_i)$ for $A$, with real eigenvalues $a_i$. For each $i$, $w_{ij}=|\langle v_j,e_i\rangle|^2$ sums to one over $j$, and $|a_i|\le\sum_j w_{ij} b_j$. Apply Jensen to $t\mapsto|t|^p$ with this discrete probability law: $|a_i|^p\le\sum_j w_{ij} b_j^p$. Summing in $i$, interchange the nonnegative sums and use $\sum_i w_{ij}=1$ for each $j$. This gives $\sum_i |a_i|^p\le\sum_j b_j^p$. On a self-adjoint eigenbasis the singular values are precisely the absolute eigenvalues with zeros omitted, so taking $p$th roots proves the claim (also immediate on the zero space).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=181), AMS Graduate Studies in Mathematics 157 (2014). The order bound is posed as an exercise in §6.3, Problem 6.12, printed p. 169; see (6.21)–(6.22), p. 165, for the norm and class, and Corollary 4.13, p. 141, for the comparison underlying the exercise hint.
