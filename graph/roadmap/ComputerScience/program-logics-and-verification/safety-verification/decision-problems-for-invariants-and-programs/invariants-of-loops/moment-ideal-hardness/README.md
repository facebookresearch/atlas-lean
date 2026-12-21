# Uncomputability of moment invariant ideals

For every fixed positive moment order, no algorithm computes a finite basis of the
moment invariant ideal of every guarded probabilistic loop with affine updates. Even
finitely many transitions, rational coefficients and probabilities, and Boolean
combinations of affine equalities and inequalities as guards suffice for this result.

## Idea

The Post correspondence problem asks whether some nonempty sequence of word pairs
spells the same word on both sides. A loop samples pairs uniformly and records a match
in a flag. The reduction asks about just one linear polynomial: the expected value of
that flag. The question is whether it stays zero at every step.

Müllner, Moosbrugger and Kovács contrast this uniform choice with the nondeterministic
choice in the guarded affine invariant problem they attribute to Müller-Olm and Seidl
(2004) (not read; unverified).

## Statements

- [Moment invariant ideals of guarded affine probabilistic loops are uncomputable](no-basis-algorithm.md)
- [Guarded affine loop for a Post correspondence instance](pcp-loop.md)
- [The first moment that detects a PCP solution](pcp-first-moment.md)

## Sources

- Julian Müllner, Marcel Moosbrugger and Laura Kovács, [*Strong Invariants Are Hard: On the Hardness of Strongest Polynomial Invariants for (Probabilistic) Programs*](https://arxiv.org/abs/2307.10902v2), arXiv:2307.10902v2 (2023), §5.3, discussion preceding Theorem 5.8, the theorem and its proof, pp. 21–22. Published in [*Proceedings of the ACM on Programming Languages* 8 (POPL), 882–910 (2024)](https://doi.org/10.1145/3632872).
