# The essential norm from orthonormal coordinate tails

Let $T$ be a bounded operator on an infinite-dimensional separable complex Hilbert space $H$. Fix any orthonormal basis $(e_j)_{j\ge1}$, for each integer $n\ge1$ let $P_n$ project orthogonally onto the span of its first $n$ vectors, and put $Q_n=I-P_n$. The essential norm is the distance in operator norm to the compact operators on $H$:

$$
\|T\|_{\mathrm{ess}}=\inf_{K\text{ compact}}\|T-K\|.
$$

Each of the three sequences $\|TQ_n\|$, $\|Q_nT\|$ and $\|Q_nTQ_n\|$ is nonincreasing and tends to $\|T\|_{\mathrm{ess}}$. Thus their common limit is independent of the chosen basis, and it is zero exactly when $T$ is compact. At a fixed cutoff the input-tail norm is already an exact approximation error:

$$
\min_{A\in\mathcal B(H),\ A=AP_n}\|T-A\|=\|TQ_n\|,
$$

attained by $A=TP_n$. The constraint means that $A$ uses only the first $n$ input coordinates; it does not allow all operators of rank at most $n$.

## Depends on

- [Compact Endomorphism Ideal](../calkin/compact-endomorphism-ideal.md)
- [Closed subspaces as ranges of orthogonal projections](../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)
- [An infinite-dimensional separable Hilbert space admits a Hilbert basis indexed by $\mathbb{N}$](../../../hilbert-spaces/separable-hilbert-spaces/exists-hilbert-basis-nat.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Coordinate tails of a bounded operator detect compactness](coordinate-tails-detect-compactness.md), for $\|KQ_n\|\to0$ and $\|Q_nK\|\to0$ for compact $K$
- [The operator norm is submultiplicative](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md), for the monotony, the upper bound and the fixed cutoff
- [Closed subspaces as ranges of orthogonal projections](../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md), for $\|Q_n\|\le1$
- [Finite-rank operators are compact](../../spectral-theory/spectrum-of-finite-rank-operators/is-compact-operator-of-finite-dimensiona.md).
- [Compact operators as a closed star ideal](../calkin/compact-endomorphism-closed-star-ideal.md), for the norm closedness of the compact operators.

## Expansion

The vanishing of the coordinate tails of a compact operator has [its own page](coordinate-tails-detect-compactness.md). With it, the proof compares $T$ with $T-K$ for compact $K$ and with its finite-rank truncations. It remains to look for a published form of the main result.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §5.2, printed p. 151: compact operators as the norm limits of finite-rank operators.

The main result is derived here.
