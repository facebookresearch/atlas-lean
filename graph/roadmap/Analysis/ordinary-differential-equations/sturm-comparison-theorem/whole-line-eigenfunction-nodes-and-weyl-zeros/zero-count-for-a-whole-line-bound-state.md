# Zero count for a whole-line bound state

Let $q$ be real and locally integrable on $\mathbb R$ with $\sup_{j\in\mathbb Z}\int_j^{j+1}|q|<\infty$. Let $H$ be the lower-semibounded self-adjoint realization of $-d^2/dx^2+q$ given by the form $h[u]=\int_{\mathbb R}(|u'|^2+q|u|^2)\,dx$ on $H^1(\mathbb R)$. Enumerate the eigenvalues strictly below the bottom of the essential spectrum in increasing order, starting with $\lambda_0$. If $\lambda_n$ exists, a nonzero eigenfunction for $\lambda_n$ has exactly $n$ distinct zeros in $\mathbb R$. The points at infinity are not counted.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)

## Proof depends on

- [Cutting an eigenfunction at its nodes](cutting-an-eigenfunction-at-its-nodes.md): the disjoint pieces span a space of dimension one more than the number of nodes, with constant Rayleigh quotient.
- [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-integration-against-a-pvm.md): if the projection onto energies at most the eigenvalue killed a nonzero trial vector, its spectral integral would be strictly greater than that eigenvalue times its squared norm.

## Expansion

Attach the ordered-energy comparison of Theorem 9.39, including its endpoint Wronskian condition for the two unbounded end intervals, pp. 253–254. The equal-form trial space counts the **closed** spectral cutoff in the proof of Theorem 9.40.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=266), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.7, Theorem 9.40 and its proof, p. 254; Theorem 9.39, pp. 253–254; §9.2, simplicity discussion after Theorem 9.10, p. 228; §4.5, Theorem 4.15(i) and its projection argument, pp. 141–142.
