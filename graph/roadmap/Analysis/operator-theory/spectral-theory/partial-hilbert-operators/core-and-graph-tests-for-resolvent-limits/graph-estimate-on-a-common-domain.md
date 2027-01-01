# Graph estimate on a common domain

Let $A_n$ and $A$ be self-adjoint operators on a separable complex Hilbert space, with $D(A_n)=D(A)$ for all $n$. For a nonreal $z$ write $R_B(z)=(B-zI)^{-1}$. Suppose there are nonnegative $a_n,b_n\to0$ such that

$$\|(A_n-A)u\|\le a_n\|u\|+b_n\|Au\|\qquad(u\in D(A)).$$

For every $n$, $\|R_{A_n}(i)-R_A(i)\|\le a_n+b_n$, hence the resolvent difference tends to zero in operator norm. For bounded self-adjoint operators one has $\|R_{A_n}(i)-R_A(i)\|\le\|A_n-A\|$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Normed vector space](../../../../banach-spaces/normed-spaces/normed-space.md)

## Proof depends on

- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): at $i$ the absolute values of the spectral multipliers for $R_A(i)$ and $AR_A(i)$ are at most one.
- [The operator norm is submultiplicative](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md): apply the graph estimate to $R_A(i)x$, then the bound for $R_{A_n}(i)$.
- [Second resolvent identity on a common domain](second-resolvent-identity-on-a-common-domain.md): with $B=A_n$ and $z=i$, factor the resolvent difference as $R_{A_n}(i)(A-A_n)R_A(i)$ before applying the graph estimate.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=192), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.6, definition (6.49), p. 179, Lemma 6.34, (6.52) and its proof, p. 180, and Corollary 6.35, p. 181; §2.4, (2.69)–(2.71), p. 83.
