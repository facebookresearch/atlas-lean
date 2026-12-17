# Inverse intervals and distortion for the Gauss map

A digit tells us which inverse of the fractional reciprocal to take. A word tells us how to compose those inverses. The resulting intervals shrink with word length, but the Jacobian on any one of them varies by a bounded factor relative to its mean. This gives both the symbolic description of the map and a proof of ergodicity that does not use a spectral gap.

## Expansion

- For $I=[0,1]$ and a nonempty positive digit word $w$, establish the exact length $1/[q(q+q')]$ of the closed image $b_w(I)$, where $(q',q)$ is the bottom row of the word's convergent matrix. Show that $q=q_n\ge n$ at depth $n$ and use this to obtain uniform shrinkage of the hulls.

- Show that reading successive digits gives a homeomorphism from $U=I\setminus\mathbb Q$ onto the space of sequences of positive integers with the discrete-alphabet product topology, and that it intertwines $G|_U$ with the one-sided left shift. Show that the irrational cylinders are clopen and generate the Borel sets of $U$.

- Establish the finite-cylinder approximation used in the ergodicity proof. The fixed-depth partitions refine one another, so the union of their $\sigma$-algebras is a Boolean algebra that generates the Borel sets of $U$. Apply approximation by a generating algebra (Paulin, Lemma 5.2, p. 126) in the Gauss probability $\mu$ to approximate any Borel set in symmetric difference by a union of cylinders at one depth. Truncate this countable union to a finite disjoint union at the same depth with arbitrarily small additional error.

- Deduce ergodicity on $U$, which has full Gauss measure. If a Borel set $E$ is invariant modulo $\mu$-null sets, invariance of $\mu$ implies that $G^{-n}(E)$ and $E$ agree modulo null sets for every $n\ge1$. For a finite cylinder union $B$ at depth $n$, the lower Rényi bound therefore gives $\mu(B\cap E)\ge c\mu(B)\mu(E)$. Take such unions converging to $U\setminus E$ in symmetric-difference measure. Then $\mu(B\cap E)$ tends to zero and $\mu(B)$ tends to $1-\mu(E)$, so $\mu(E)$ is zero or one. Since the rational points have measure zero, the same conclusion holds on $I$.

## Depends on


- [Convergent matrix in digit order](../../../NumberTheory/continued-fractions-expansions/part-01/gauss-kuzmin-masses-of-continued-fraction-string/convergent-matrix.md)
- [Fundamental interval of a finite string](../../../NumberTheory/continued-fractions-expansions/part-01/gauss-kuzmin-masses-of-continued-fraction-string/cf-cylinder.md)
- [The one-sided left shift](../../ergodic-theory/mixing/shift.md)
- [Ergodicity via the invariant σ-algebra](../../not-yet-classified/ergodic-structure/ergodic-iff-invariants-trivial.md)
- [The Gauss law on finite strings](../../../NumberTheory/continued-fractions-expansions/part-01/gauss-kuzmin-masses-of-continued-fraction-string/gauss-kuzmin-mass.md)
- [The inverse Gauss branch for a digit word](gauss-word-inverse.md)

## Proof depends on


- [One-dimensional substitution with absolute Jacobian](../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md)
- [The unweighted fixed-function identity](../../../NumberTheory/continued-fractions-expansions/part-01/gauss-kuzmin-wirsing-operator/is-eigenvalue-one.md)
- [The absolute Jacobian of a Gauss inverse word](gauss-word-jacobian.md)
- [The Gauss map preserves the Gauss probability](gauss-measure-invariance.md)
- [Rényi bounds for Gauss cylinders at a fixed depth](gauss-cylinder-renyi-bounds.md)

## Sources

- Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §§6.3.1–6.3.2, pp. 48–51, especially Lemmas 6.4, 6.5, 6.8 and Proposition 6.6.
- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27 preliminary notes, build of 27 November 2026, §§6.2.1–6.2.2, pp. 152–155, equations (70)–(71), Lemmas 6.6, 6.8 and Proposition 6.7; for approximation by the generating algebra, Lemma 5.2 (p. 126) and its application in Lemma 6.11 (p. 156).
