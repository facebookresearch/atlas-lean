# Closed semilinear separation for one rational matrix is decidable

There is an algorithm which, given a positive integer $d$, a matrix $A\in\mathbb{Q}^{d\times d}$ and points $x,y\in\mathbb{Q}^d$, decides whether there exists a topologically closed semilinear set $I\subseteq\mathbb{R}^d$ such that

$$
x\in I, \qquad AI\subseteq I, \qquad y\notin I.
$$

The set $I$ must be a finite union of polyhedra defined by linear inequalities with real algebraic coefficients.

## Depends on

- [Orbit instances](../invariants-of-loops/orbit-instance.md)
- [Semilinear sets in real space](../invariants-of-loops/is-semilinear.md)
- [Closed separating invariants](../invariants-of-loops/has-closed-separating-invariant.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Reach instances](../invariants-of-loops/is-reach.md)
- [Jordan normal form](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/exists-jordan-normal-form-of-splits.md)
- [Skolem–Mahler–Lech theorem](../../../../../NumberTheory/linear-recurrences/recurrence-theory/skolem-mahler-lech.md)

## Expansion

Follow the decision procedure for Orbit instances (§3.2 and §5). Separate the reachability test from the effective change of basis and normalization (Lemmas 17–18). After normalization, treat the constructions for eigenvalues off the unit circle and for nontrivial Jordan blocks at roots of unity (§5.2). The remaining case needs the minimal invariant of §5.3, including the use of Skolem–Mahler–Lech in the diagonal case. Keep closedness throughout.

## Sources

- N. Fijalkow, E. Lefaucheux, P. Ohlmann, J. Ouaknine, A. Pouly and J. Worrell, *On the Monniaux Problem in Abstract Interpretation*, SAS 2019, LNCS 11822, [arXiv:1907.08257v1](https://arxiv.org/abs/1907.08257v1), Theorem 3 (p. 4), §2.2 (pp. 5–6), §3.2 through Theorem 11 (pp. 7–8) and §§5.1–5.3 (pp. 15–18).
