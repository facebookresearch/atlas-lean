# Zero count for a whole-line bound state

Let $q$ be real and locally integrable on $\mathbb R$ with $\sup_{j\in\mathbb Z}\int_j^{j+1}|q|<\infty$. Let $H$ be the lower-semibounded self-adjoint realization of $-d^2/dx^2+q$ given by the form $h[u]=\int_{\mathbb R}(|u'|^2+q|u|^2)\,dx$ on $H^1(\mathbb R)$. By an eigenfunction we mean the solution representative of a nonzero $\psi\in D(H)$ with $H\psi=\lambda\psi$: $\psi$ and $\psi'$ are locally absolutely continuous and the differential equation holds almost everywhere. The essential spectrum is the spectrum with the isolated eigenvalues of finite multiplicity removed. Enumerate the eigenvalues strictly below the bottom of the essential spectrum in increasing order, starting with $\lambda_0$. If $\lambda_n$ exists, a nonzero eigenfunction for $\lambda_n$ has exactly $n$ distinct zeros in $\mathbb R$. The points at infinity are not counted.

## Depends on

- [Representation of a densely defined closed nonnegative form](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md): shift $h$ by $b\|\cdot\|^2$ so the form is nonnegative, closed with form norm equivalent to the $H^1$ norm; subtract $bI$ from the represented operator.
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): here $k=1$, $p=2$, in one dimension; for complex functions apply the weak-derivative definition to the real and imaginary parts.
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): local absolute continuity means this condition on every compact subinterval.

## Proof depends on


- [Cutting an eigenfunction at its nodes](cutting-an-eigenfunction-at-its-nodes.md): the disjoint pieces span a space of dimension one more than the number of nodes, with constant Rayleigh quotient.
- [Representation of a densely defined closed nonnegative form](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md): shift $H$ by $b$ so that $H+bI\ge0$. For a form vector $v$, $h[v]+b\|v\|^2=\|(H+bI)^{1/2}v\|^2$; spectral integration of the square root therefore gives $h[v]=\int t\,d\mu_v(t)$ without requiring $v\in D(H)$.
- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): if the projection onto energies at most the eigenvalue killed a nonzero trial vector, its spectral integral would be strictly greater than that eigenvalue times its squared norm.
- [Eigenvalue simplicity from square integrability at one endpoint](simplicity-from-one-endpoint.md)
- [Wronskian increment for solutions at two energies](wronskian-increment-at-two-energies.md)

## Expansion

Attach the ordered-energy zero comparison of Theorem 9.39 (pp. 253–254) and establish that the Wronskian of the whole-line eigenfunctions tends to zero at both infinities. The finite-interval Wronskian identity alone gives neither the endpoint values nor the zero comparison. To apply the simplicity criterion after Theorem 9.10 (p. 228), show that at each listed eigenvalue there is a solution that fails to be square integrable near at least one infinite endpoint. Then identify the range of the spectral projection onto $(-\infty,\lambda_n]$ with the orthogonal sum of the eigenspaces at $\lambda_0,\ldots,\lambda_n$, including the eigenspace at the cutoff, and deduce that its rank is $n+1$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=266), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.7, Theorem 9.40 and its proof, p. 254; Theorem 9.39, pp. 253–254; §9.2, simplicity discussion after Theorem 9.10, p. 228; §4.5, Theorem 4.15(i) and its projection argument, pp. 141–142. For the solution representative see §9.1, (9.1), (9.3) and Theorem 9.1, pp. 217–218. For the essential spectrum see §4.4, p. 140. The form-domain spectral integral (first absolute moment, not second moment) is §3.1, (3.52)–(3.53), p. 109. For the shifted form and its norm see Lemmas 9.32–9.33, (9.119)–(9.121), pp. 250–251.
