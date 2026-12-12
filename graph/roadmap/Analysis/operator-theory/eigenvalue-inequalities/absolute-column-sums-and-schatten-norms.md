# When absolute column sums bound a Schatten norm

Let $K$ be a compact operator on a separable complex Hilbert space with orthonormal basis $(e_k)$. Write $K_{jk}=\langle e_j,K e_k\rangle$, $d_k=\sum_j |K_{jk}|$, and $\|K\|_p=(\sum_m s_m(K)^p)^{1/p}$, where the singular values $s_m(K)$ are the square roots of the nonzero eigenvalues of $K^*K$, counted with multiplicity. Allow infinite sums. Then

$$\|K\|_p\le\left(\sum_k d_k^p\right)^{1/p}$$

for every $1\le p<\infty$ if $K=K^*$. Without self-adjointness the inequality still holds for $1\le p\le2$, but fails in general for every $p>2$.

## Depends on

- [Adjoint of a bounded operator between Hilbert spaces](../bounded-operators/hilbert-adjoint-operator.md): self-adjointness implies that entries reflected across the diagonal are complex conjugates; in particular the absolute row and column sums then agree.
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): the basis can be indexed by a finite or countably infinite set.

## Proof depends on

- [Spectral theorem for compact normal operators](../spectral-theory/compact-normal-hilbert-basis.md): it suffices to consider $\sum_k d_k^p<\infty$, so $d$ is bounded. In the self-adjoint case let $D$ be diagonal with entries $d_k$. For a finitely supported vector $v$, bound the absolute quadratic form of $K$ by $\sum_{j,k}|K_{jk}|(|v_j|^2+|v_k|^2)/2\le\sum_k d_k|v_k|^2$. Truncating $v$ extends this to all vectors since $K,D$ are bounded. Choose an orthonormal eigenbasis $(v_m)$ for $K$, with eigenvalues $\lambda_m$. Put $w_{mk}=|\langle e_k,v_m\rangle|^2$; its row and column sums are one by Parseval. Then $|\lambda_m|\le\sum_k w_{mk}d_k$.
- [Jensen's inequality](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md): convexity gives $|\lambda_m|^p\le\sum_k w_{mk}d_k^p$. Sum the nonnegative terms in either order to obtain the claim, since the singular values of $K=K^*$ are the absolute eigenvalues with zeros omitted. For arbitrary compact $K$, instead diagonalize the positive compact operator $K^*K$ in an orthonormal basis $(v_m)$, writing its eigenvalues as $s_m^2$ including zeros. Now $\|Ke_k\|^2=\sum_m w_{mk}s_m^2$. For $1\le p\le2$ concavity of $t^{p/2}$ on the nonnegative axis gives $\sum_m w_{mk}s_m^p\le\|Ke_k\|^p\le d_k^p$; use finite sums with leftover weight at zero and pass to the limit if necessary. Sum over $k$ using the row sums. Finally the two-by-two matrix with first row $(1,1)$ and second row zero has column sums $(1,1)$ and a single positive singular value $\sqrt2$ because its adjoint product has eigenvalues $0,2$. For $p>2$ its proposed upper bound $2^{1/p}$ is strictly smaller.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=181), AMS Graduate Studies in Mathematics 157 (2014), §6.3. The column-sum estimate is posed as an exercise in Problem 6.13, printed p. 169; the Schatten norm is defined in (6.21)–(6.22), p. 165. The order argument in the hint applies to self-adjoint operators. The unrestricted range of exponents above is determined here.
