# An operator core is a core for the positive square root

Let $A$ be a nonnegative self-adjoint operator on a separable complex Hilbert space. Suppose $D\subseteq D(A)$ is a linear subspace dense in $D(A)$ for the graph norm $\|v\|_A=(\|v\|^2+\|Av\|^2)^{1/2}$. Then $D$ is dense in the entire form domain $D(A^{1/2})$ for the norm

$$\|v\|_{\rm form}=(\|v\|^2+\|A^{1/2}v\|^2)^{1/2}.$$

In other words, the same subspace is an operator core for $A^{1/2}$. Density in the weaker form norm here is a conclusion, not a second assumption.

## Depends on

- [Graph-norm criterion for closedness, and the closure as the smallest closed extension](../../../operator-theory/symmetric-and-closed-unbounded-operators/graph-norm-and-smallest-closed-extension.md): graph density means simultaneous approximation of a vector and its operator image.
- [Representation of a densely defined closed nonnegative form](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md): the associated nonnegative form has domain $D(A^{1/2})$ and diagonal $\|A^{1/2}v\|^2$.

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): write $A=\int\lambda\,dP$ with $P$ supported in $[0,\infty)$; the positive square root is $A^{1/2}=\int\sqrt\lambda\,dP$.
- [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): $D(A)=\{v:\int\lambda^2d\mu_v<\infty\}$ and $D(A^{1/2})=\{v:\int\lambda\,d\mu_v<\infty\}$, with $\|A^{1/2}v\|^2=\int\lambda\,d\mu_v$ and, for $u\in D(A)$, $\langle u,Au\rangle=\int\lambda\,d\mu_u$. For $v\in D(A^{1/2})$ put $v_N=P([0,N])v$. Then $\int\lambda^2d\mu_{v_N}\le N^2\|v\|^2$, so $v_N\in D(A)$, and the squared form error is $\int_{(N,\infty)}(1+\lambda)\,d\mu_v$.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the squared form error for this truncation is $\int_{(N,\infty)}(1+\lambda)\,d\mu_v\to0$, because $1+\lambda$ is integrable against $\mu_v$. This approximates every form-domain vector by vectors in $D(A)$.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): for $u\in D(A)$, $\|A^{1/2}u\|^2=\langle u,Au\rangle\le\|u\|\,\|Au\|$. Thus convergence to zero in graph norm implies convergence to zero in form norm. Approximate each truncated vector in graph norm from $D$ closely enough to make its form error less than $1/N$, then use the triangle inequality.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=95), AMS Graduate Studies in Mathematics 157 (2014), §2.3: the operator-core to form-core implication is posed as an exercise in Problem 2.16, p. 83. Here it is stated in the nonnegative case of the form construction (2.47)–(2.51), p. 77; form cores are defined on p. 81. The truncation and approximation argument above verifies this case.
