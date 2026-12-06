# Frobenius–Schur indicator

Let $G$ be a finite group and $V$ an irreducible finite-dimensional complex representation of $G$, with dual representation $V^*$. Say that $V$ is

- of *complex type* if $V$ is not isomorphic to $V^*$;
- of *real type* if $V$ carries a nondegenerate symmetric bilinear form invariant under $G$;
- of *quaternionic type* if $V$ carries a nondegenerate skew-symmetric bilinear form invariant under $G$.

Each irreducible $V$ is of exactly one of these types. The *Frobenius–Schur indicator* $\mathrm{FS}(V)$ is $0$, $1$ or $-1$ according as $V$ is of complex, real or quaternionic type.

## Remarks

That $\mathrm{FS}(V)$ is $1$, $0$ or $-1$ exactly when $V$ is of real, complex or quaternionic type is stated in [the indicator of real type](frobenius-schur-indicator-eq-one-iff.md), [the indicator of complex type](frobenius-schur-indicator-eq-zero-iff.md) and [the indicator of quaternionic type](frobenius-schur-indicator-eq-neg-one-iff.md), and that it takes only these three values in [the values of the indicator](frobenius-schur-indicator-eq-zero-or-eq.md).

## Expansion

Statement prerequisites:

- [Character of a representation](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md), for representations of $G$ (irreducibility and duals are used as in the cited source; no general definition page for them is linked)

Proof prerequisites:

- [Schur's lemma, dimension form](../../../RepresentationTheory/finite-group-representations/schur-s-lemma-and-multiplicities/finrank-intertwining-map-eq-one-or-zero.md), since an invariant bilinear form on $V$ is an intertwiner $V \to V^*$, so the invariant forms form a space of dimension $0$ or $1$, nonzero exactly when $V \cong V^*$, and that space is spanned by a symmetric or by a skew-symmetric form

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, version of January 10, 2011, <https://math.mit.edu/~etingof/replect.pdf>, Section 4.1, the definition of the three types and Definition 4.3, p. 47; for "exactly one of these types", Section 3.4, p. 36, Proposition 1.16 and Corollary 1.17, pp. 8–9, the hint to Problem 4.1, p. 47, and the proof of Theorem 4.4, pp. 47–48.
- V. Serganova, *Representation theory*, lecture notes, week 5, <https://math.berkeley.edu/~serganov/math252/notes5.pdf>, Lemma 1.1, Corollary 1.2 and Lemma 1.3, pp. 1–2 (uniqueness up to a scalar of a nonzero invariant form on an irreducible representation, and the three types distinguished by $m_\rho \in \{1, 0, -1\}$).
