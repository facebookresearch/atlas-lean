# Semilinear separating invariants for two rational matrices are undecidable

Even for unguarded affine programs with one control location and two transitions, the existence of a semilinear separating invariant is undecidable.

**Theorem.** No algorithm decides, on input a positive integer $d$, two matrices $A,B \in \mathbb{Q}^{d \times d}$ and points $x,y \in \mathbb{Q}^d$, whether there is a semilinear set $I \subseteq \mathbb{R}^d$ such that

$$
x \in I, \qquad AI \subseteq I, \qquad BI \subseteq I, \qquad y \notin I.
$$

Here $I$ is a finite union of polyhedra defined by strict or weak linear inequalities with real algebraic coefficients. It need not be topologically closed.

## Depends on

- [Semilinear sets in real space](is-semilinear.md)
- [Semilinear invariant problem](semilinear-invariant-problem.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability on robust instances](../semilinear-separation/robust-instances.md)

## Informally uses

- [The shift and apply construction](../semilinear-separation/shift-and-apply.md)

## Expansion

The reduction starts from [infinite Post correspondence with nine pairs](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/the-infinite-post-correspondence-problem-is-unde.md) ($\omega$-PCP). The [closed case](../semilinear-separation/closed-separation-under-packing.md) packs nine matrices of dimension three. The robust construction in Appendix A (pp. 19–22) instead uses sixteen matrices of dimension $21$.

The paragraph after Theorem 10 (§3.1, p. 7) reuses the encoding of §4.2, not the assumption of closedness. Spell out the effective packing for this unguarded family and verify both transfers of separating invariants without a closedness hypothesis. Keep track of the rational input data throughout.

## Remarks

The source's claims beyond the statement above.

- Fijalkow et al. (Remark 2, p. 4) give $d=336$ as a sufficient fixed dimension without claiming optimality. They also report that the proof works for semialgebraic sets and for semilinear sets with rational, algebraic or real coefficients.
- Requiring closedness leads to different bounds and a contrast between [two matrices in dimension 27](../semilinear-separation/two-matrices-in-dimension-27.md) and [one matrix](../semilinear-separation/one-matrix.md) (Remark 2 and Theorem 3, p. 4). For one transition the authors recall decidability for semialgebraic invariants (§1, p. 4, paragraph before Theorem 3); their semilinear decision results require closedness (§3.2, p. 7).

## Sources

- N. Fijalkow, E. Lefaucheux, P. Ohlmann, J. Ouaknine, A. Pouly and J. Worrell, *On the Monniaux Problem in Abstract Interpretation*, SAS 2019, LNCS 11822, [arXiv:1907.08257v1](https://arxiv.org/abs/1907.08257v1), §1, Theorem 1, Remark 2 and Theorem 3 (pp. 3–4), §2.2 (pp. 5–6), §§3.1–3.2 (p. 7), §4.2 (p. 13) and Appendix A (pp. 19–22).
