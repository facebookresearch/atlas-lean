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

- [An infinite-dimensional separable Hilbert space is isometrically isomorphic to $\ell^2$](../../../hilbert-spaces/separable-hilbert-spaces/separable-hilbert-iso-l2.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Finite-rank approximation of compact operators](exists-finite-rank-approx.md)

- [Finite-rank operators are compact](../../spectral-theory/spectrum-of-finite-rank-operators/is-compact-operator-of-finite-dimensiona.md).
- [Compact operators as a closed star ideal](../calkin/compact-endomorphism-closed-star-ideal.md), for the norm closedness of the compact operators.

## Expansion

A good expansion links these prerequisites:

- Coordinate tails of a compact operator vanish: $\|KQ_n\|\to0$ and $\|Q_nK\|\to0$ for compact $K$ (input side: Teschl, proof of Lemma 6.9 (iv) ⇒ (i), printed pp. 162–163).
- Parseval's identity for an orthonormal basis: $\|Q_nv\|^2=\sum_{j>n}|\langle e_j,v\rangle|^2$.
- [Compact operators as a closed star ideal](../calkin/compact-endomorphism-closed-star-ideal.md), for the norm closedness of the compact operators.
- [Finite-rank operators are compact](../../spectral-theory/spectrum-of-finite-rank-operators/is-compact-operator-of-finite-dimensiona.md).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §5.2, printed p. 151: compact operators as the norm limits of finite-rank operators.

The main result is derived here.
