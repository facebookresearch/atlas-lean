# Matching compact spectra by sign and rank

Let $A$ and $B$ be compact self-adjoint operators on possibly different real or complex Hilbert spaces. For $T=A,B$, consider lists indexed by the positive integers in which each nonzero eigenvalue $s$ of $T$ occurs $\dim\ker(T-sI)$ times, with $I$ the identity. All other entries must be zero, with no restriction from the dimension of $\ker T$.

Among all such lists $a$ for $A$ and $b$ for $B$, the minimum of $\sum_{j\ge 1}(a_j-b_j)^2$ is attained by matching separately on each side of zero:

- List the positive eigenvalues $p_1(T)\ge p_2(T)\ge\cdots$ and the negative eigenvalues $q_1(T)\le q_2(T)\le\cdots$, with the multiplicities above.
- Continue each finite list with zeros, including when it is empty. Pair entries of the same rank in the two positive lists and likewise in the two negative lists.

Writing $d_2(A,B)$ for the square root of the minimum, the matching formula is

$$
d_2(A,B)^2=\sum_{k\ge1}\left((p_k(A)-p_k(B))^2+(q_k(A)-q_k(B))^2\right).
$$

All sums take values in $[0,\infty]$. The pairing can be read as a single pair of lists by interleaving the positive and negative lists.

## Expansion

Separate the finite matching problem from the passage to compact spectra, including the case of divergent sums of squares.

## Depends on

- [Hilbert space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../Analysis/operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Eigenvalues of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Eigenspace of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [Extended enumeration of eigenvalues](extended-eigenvalue-enumeration.md), for the list convention in the separable complex case.

## Proof depends on

- [Finiteness of large eigenvalues of a compact self-adjoint operator](../../../../Analysis/operator-theory/spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/finite-eigenvalues-of-ge.md)
- [Riesz–Schauder theorem, kernel part](../../../../Analysis/operator-theory/compact-and-fredholm/riesz-schauder-theory/finite-dimensional-ker.md)

## Sources

- L. Rosasco, M. Belkin and E. De Vito, [*On Learning with Integral Operators*](https://jmlr.org/papers/volume11/rosasco10a/rosasco10a.pdf), Journal of Machine Learning Research 11 (2010), §§2.1–2.2, pp. 908–909 and §2.5, pp. 910–911, for multiplicity and optional zeros in the separable complex setting.
- A. Chatterjee and J. Huang, [*Fluctuation of the Largest Eigenvalue of a Kernel Matrix with application in Graphon-based Random Graphs*](https://arxiv.org/abs/2401.01866v3), arXiv:2401.01866v3 (2025), Appendix E, Theorem E.1 and its proof, pp. 47–48, and Lemma E.1, p. 48, (E.5)–(E.6), for the two orders and the separate zero padding only. The arXiv listing (read 2026-12-23) records acceptance by the Annals of Applied Probability. The minimum formula is derived here.
