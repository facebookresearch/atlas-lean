# Moment invariant ideals of guarded affine probabilistic loops are uncomputable

Fix a positive integer $\ell$. There is no algorithm that computes a finite generating
set for the moment invariant ideal $\mathbb I^{\le \ell}$ of a given guarded probabilistic
loop with affine updates. This holds even when the input is a finite list of transitions
with rational affine updates, rational probabilities and guards given by Boolean
combinations of rational affine equalities and inequalities.

The input loop starts with all variables zero, executes one initialization transition
and then takes a self-loop at each step. At every configuration the enabled transitions
have probabilities summing to one. The generators sought are polynomials over the
algebraic numbers in the formal moments of monomials of total degree at most $\ell$.
They must generate all polynomial relations that hold among these moments after every
number of transitions, including zero. The degree of the relations is not bounded by
$\ell$.

## Depends on

- [Moment invariant ideal of a probabilistic loop](../moment-invariant-ideal.md)

## Proof depends on

- [The Post correspondence problem is undecidable over the binary alphabet](../../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/not-tm2-decidable-pcp-bool.md)
- [The first moment that detects a PCP solution](pcp-first-moment.md)
- [Buchberger's algorithm terminates with a Gröbner basis](../../../../../../RingTheory/ideals-and-constructions/gr-bner-bases/buchberger-algorithm-terminates.md)
- [Division algorithm for multivariate polynomials](../../../../../../RingTheory/ideals-and-constructions/gr-bner-bases/division-algorithm.md)
- [Ideal membership by remainder zero](../../../../../../RingTheory/ideals-and-constructions/gr-bner-bases/mem-iff-remainder-eq-zero.md)

## Sources

- Julian Müllner, Marcel Moosbrugger and Laura Kovács, [*Strong Invariants Are Hard: On the Hardness of Strongest Polynomial Invariants for (Probabilistic) Programs*](https://arxiv.org/abs/2307.10902v2), arXiv:2307.10902v2 (2023), §§2.1–2.2, pp. 4–7, Definitions 5.1 and 5.2, p. 18, and §5.3, Theorem 5.8 and its proof, including Figure 3, pp. 21–22. Published in [*Proceedings of the ACM on Programming Languages* 8 (POPL), 882–910 (2024)](https://doi.org/10.1145/3632872).
