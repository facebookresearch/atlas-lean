# Representability of matroids over division rings is undecidable

**Theorem (Kühne, Pendavingh and Yashfe).** Given a finite matroid $M$ by its rank function, no algorithm decides whether $M$ is representable over some division ring. For each fixed $p$, either zero or a prime, it is also undecidable whether $M$ is representable over some division ring of characteristic $p$. Finally, there exists a single division ring $D$ for which no algorithm decides whether $M$ is representable over $D$. In this last problem only the matroid is input; the ring does not vary with it.

## Proof idea

Fix a finite group presentation with unsolvable word problem. Macintyre translates the question whether a word is trivial into validity of a multiplicative Horn sentence over division rings. The von Staudt construction encodes **failure** of that sentence: it produces finitely many matroids, at least one representable exactly when there is a counterexample. A representability algorithm would therefore decide triviality by answering the finitely many tests and checking that all answers are negative. The same argument works in prescribed characteristic and, with the presentation fixed, over Macintyre’s single witness ring.

## Remarks

Bérczi, Gehér, Imolay, Lovász, Padró and Schwarcz state the first two undecidability results even for connected matroids of rank three (Proposition 2.7 of their preprint). They note that the construction already has rank three, that loops may be deleted, and that every disconnected loopless rank-three matroid is representable over every infinite field. The connected rank-three refinement is not asserted here for the single-ring problem.

The same preprint states that, given a finite matroid and a finite set $C\subseteq\{0\}\cup\{p:p\text{ is prime}\}$, representability over some division ring of characteristic in $C$ is co-recursively enumerable (Corollary 5.17(a)). In contrast to division rings, representability over some commutative field, or over a fixed finite or algebraically closed field, is decidable, as Kühne, Pendavingh and Yashfe recall in §4.

## Depends on

- [Matroids](matroids-given-by-rank-functions.md)
- [Representations of matroids over division rings](representations-of-matroids-over-division-rings.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Novikov–Boone theorem (unsolvability of the word problem)](../../../GroupTheory/presentations-and-decision-problems/word-problem-for-groups/novikov-unsolvable.md)
- [Macintyre’s reduction from groups to division rings](skew-linear-undecidability/macintyre-horn-reduction.md)
- [Encoding Horn counterexamples by matroid representations](skew-linear-undecidability/von-staudt-horn-encoding.md)

## Sources

- L. Kühne, R. Pendavingh and G. Yashfe, [“Von Staudt constructions for skew-linear and multilinear matroids”](https://doi.org/10.5070/C63160429), *Combinatorial Theory* 3 (2023), no. 1, article 16; Theorem 4.1 and §§4.1–4.2, pp. 11–13 of [arXiv:2012.07361v1](https://arxiv.org/abs/2012.07361v1).
- K. Bérczi, B. Gehér, A. Imolay, L. Lovász, C. Padró and T. Schwarcz, “Interaction between skew-representability, tensor products, extension properties, and rank inequalities”. The locators in the remarks are for the expanded preprint [arXiv:2507.10709v2](https://arxiv.org/abs/2507.10709v2), pp. 8 and 25; the earlier [SODA 2026 proceedings version](https://doi.org/10.1137/1.9781611978971.15) appeared on pp. 328–354.
