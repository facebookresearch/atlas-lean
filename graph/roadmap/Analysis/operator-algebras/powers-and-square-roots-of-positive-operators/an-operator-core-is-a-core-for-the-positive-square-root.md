# An operator core is a core for the positive square root

Let $A$ be a nonnegative self-adjoint operator on a separable complex Hilbert space. Suppose $D\subseteq D(A)$ is a linear subspace dense in $D(A)$ for the graph norm $\|v\|_A=(\|v\|^2+\|Av\|^2)^{1/2}$. Then $D$ is dense in the entire form domain $D(A^{1/2})$ for the norm

$$\|v\|_{\rm form}=(\|v\|^2+\|A^{1/2}v\|^2)^{1/2}.$$

In other words, the same subspace is an operator core for $A^{1/2}$. Density in the weaker form norm here is a conclusion, not a second assumption.

## Depends on

- [Graph-norm criterion for closedness, and the closure as the smallest closed extension](../../operator-theory/symmetric-and-closed-unbounded-operators/graph-norm-and-smallest-closed-extension.md): graph density means simultaneous approximation of a vector and its operator image.
- [Representation of a densely defined closed nonnegative form](../../operator-theory/spectral-theory/closed-nonnegative-form-representation.md): the associated nonnegative form has domain $D(A^{1/2})$ and diagonal $\|A^{1/2}v\|^2$.

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../operator-theory/spectral-theory/separable-unbounded-spectral-multiplication.md): represent $A$ as multiplication by $a\ge0$ on its maximal domain; the square root acts by $\sqrt a$. For a form-domain vector represented by $h$, truncate to $h_N=1_{\{a\le N\}}h$. Then $a h_N\in L^2$, so $h_N$ represents an operator-domain vector.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the squared form error for this truncation is $\int_{a>N}(1+a)|h|^2\to0$, because $(1+a)|h|^2$ is integrable. This approximates every form-domain vector by vectors in $D(A)$.
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): for $u\in D(A)$, $\|A^{1/2}u\|^2=\langle u,Au\rangle\le\|u\|\,\|Au\|$. Thus convergence to zero in graph norm implies convergence to zero in form norm. Approximate each truncated vector in graph norm from $D$ closely enough to make its form error less than $1/N$, then use the triangle inequality.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=95), AMS Graduate Studies in Mathematics 157 (2014), §2.3: the operator-core to form-core implication is posed as an exercise in Problem 2.16, p. 83. Here it is stated in the nonnegative case of the form construction (2.47)–(2.51), p. 77; form cores are defined on p. 81. The truncation and approximation argument above verifies this case.
