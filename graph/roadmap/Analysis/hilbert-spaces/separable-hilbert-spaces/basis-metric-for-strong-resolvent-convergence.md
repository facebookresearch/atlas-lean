# A countable basis metric for strong resolvent convergence

Fix an orthonormal basis $(e_j)_{j\ge1}$ of a separable complex Hilbert space $H$ (use only the available indices for a finite basis). For each self-adjoint operator $A$ on $H$ put $R_A=(A-iI)^{-1}$. Then

$$d(A,B)=\sum_j 2^{-j}\|(R_A-R_B)e_j\|$$

is a metric on the self-adjoint operators on $H$, allowing different operator domains. A sequence $A_n$ converges to $A$ in this metric if and only if $R_{A_n}v\to R_Av$ in norm for every $v\in H$, that is, in the strong resolvent sense at $i$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): a self-adjoint operator agrees with its adjoint on the same domain; equality in the metric must recover the domain as well as the action.

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../operator-theory/spectral-theory/separable-unbounded-spectral-multiplication.md): in a multiplication model for $A$, the inverse at $i$ is multiplication by $(f-i)^{-1}$; its norm is at most one since $f$ is real. Its values belong to $D(A)$ because $|f/(f-i)|\le1$. Applying $A-iI$ in either order on its proper domain verifies the inverse identity. Thus every difference of two such resolvents has norm at most two. The series converges to a finite nonnegative number; symmetry and the triangle inequality hold term by term.
- [A separable Hilbert space admits a countable Hilbert basis](exists-countable-hilbert-basis.md): the linear span of the basis is dense. If $d(A,B)=0$, the bounded resolvents agree on the span and hence everywhere. Their common range is $D(A)=D(B)$; for $u=R_Av=R_Bv$, both $Au$ and $Bu$ equal $v+iu$. For convergence, each basis-vector error is bounded by $2^j d(A_n,A)$, so vanishing metric distance gives pointwise convergence on the finite span. Approximate any $v\in H$ by a vector $w$ in that span: the error on $v$ is at most the error on $w$ plus $2\|v-w\|$. Conversely strong resolvent convergence sends each of the first $J$ terms to zero, while the remaining terms sum to at most $2\sum_{j>J}2^{-j}$ uniformly in $n$. Taking $J$ large and then $n$ large proves metric convergence.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=195), AMS Graduate Studies in Mathematics 157 (2014), §6.6, (6.49), p. 179, and Problem 6.20, (6.57), printed p. 183. The equivalence with convergence for this weighted basis metric is posed as an exercise in Problem 6.20. The operators here all act on the same Hilbert space.
