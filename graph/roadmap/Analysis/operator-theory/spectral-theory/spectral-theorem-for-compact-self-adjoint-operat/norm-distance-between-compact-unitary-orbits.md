# Operator-norm distance between unitary orbits of compact self-adjoint operators

Let $A$ and $B$ be compact self-adjoint operators on the same infinite-dimensional separable complex Hilbert space $H$. List the positive eigenvalues of $T$ in decreasing order, counting multiplicity, and denote them by $p_j(T)$ for $j\ge1$. Append zeros if the list is finite, including when it is empty. Define $q_j(T)=p_j(-T)$, so the two lists record the signs separately. Then

$$
 \inf_{U\ \mathrm{unitary}}\|A-UBU^*\|
 =\max\left\{\sup_{j\ge1}|p_j(A)-p_j(B)|,\ \sup_{j\ge1}|q_j(A)-q_j(B)|\right\}.
$$

In particular, $A$ lies in the norm closure of the unitary orbit $\{UBU^*:U\ \mathrm{unitary}\}$ of $B$ exactly when their nonzero eigenvalues agree with multiplicities. For actual unitary equivalence, $A=UBU^*$ for some unitary $U$, one additionally needs $\dim\ker A=\dim\ker B$. The zeros appended to a finite list of either sign do **not** count kernel vectors.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md): $H$ is a complex Hilbert space.
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): $H$ is assumed separable.
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): the norm here is the operator norm. Compactness means that the image of the unit ball has compact closure.
- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): self-adjointness means $T=T^*$, and $UBU^*$ uses the adjoint of $U$. A unitary $U$ is a surjective linear isometry of $H$, with $U^{-1}=U^*$.
- [Spectral theorem for compact self-adjoint operators (range decomposition form)](spectral-theorem-range-decomposition.md): the eigenspaces and the kernel of a compact self-adjoint operator.

## Proof depends on

- [Maximum principle for compact self-adjoint operators](exists-nonzero-eigenvalue-enumeration.md)
- [Operator norm of a diagonal operator](../../integral-and-multiplication/diagonal-operators/norm-diagonal-clm.md)
- [An infinite-dimensional separable Hilbert space admits a Hilbert basis indexed by $\mathbb{N}$](../../../hilbert-spaces/separable-hilbert-spaces/exists-hilbert-basis-nat.md)

## Expansion

A good expansion links:

- Conjugation by a unitary preserves every eigenspace dimension, including that of the kernel (no page yet).
- The ordered eigenvalue lists move by at most the norm: $|p_j(S)-p_j(T)|\le\|S-T\|$ and $|q_j(S)-q_j(T)|\le\|S-T\|$ for compact self-adjoint $S,T$ (no page yet).
- Truncation of a compact self-adjoint operator to its $N$ largest eigenvalues of each sign, within $\sup_{j>N}\max(p_j,q_j)$ in norm (no page yet).
- A bijection between two orthonormal bases of $H$ extends to a unitary (no page yet).
- Two compact self-adjoint operators with the same eigenspace dimensions for every $\lambda$, kernel included, are unitarily equivalent (no page yet).
- [Spectral theorem for compact self-adjoint operators (range decomposition form)](spectral-theorem-range-decomposition.md)
- [Maximum principle for compact self-adjoint operators](exists-nonzero-eigenvalue-enumeration.md)
- [Operator norm of a diagonal operator](../../integral-and-multiplication/diagonal-operators/norm-diagonal-clm.md)
- [An infinite-dimensional separable Hilbert space admits a Hilbert basis indexed by $\mathbb{N}$](../../../hilbert-spaces/separable-hilbert-spaces/exists-hilbert-basis-nat.md)
- [Compact operators as a closed star ideal](../../compact-and-fredholm/calkin/compact-endomorphism-closed-star-ideal.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=172), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §6.2, Theorem 6.6 and (6.6), printed p. 160, for the setting: the spectral decomposition of a compact self-adjoint operator, with finite multiplicities away from zero, from which the two eigenvalue lists are formed.

- E. A. Azoff and C. Davis, *On distances between unitary orbits of self-adjoint operators*, Acta Sci. Math. (Szeged) 47 (1984), 419–439, Theorem 1.3, Proposition 2.3 and §4 (not read; unverified). The distance and orbit-closure criteria specialize to compact self-adjoint operators. For the eigenvalue lower bound see H. Weyl, Math. Ann. 71 (1912), Satz I (not read; unverified). O. Post and S. Zimmer, arXiv:2412.13165v2, §§1.3 and 3.1–3.2 (especially Proposition 3.1), provide the secondary account of these results.

The reduction to positive and negative eigenvalue sequences is worked out here. Exact unitary conjugacy also requires matching kernel multiplicities; the orbit-distance theorem is not claimed as a new result.
