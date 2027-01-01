# Common complex zeros of exponential expressions are undecidable

No algorithm decides whether finitely many exponential expressions in one complex variable vanish
together at some point of $\mathbb C$.

**Theorem (Adler).** Let $\mathcal E$ be the smallest set of functions $\mathbb C \to \mathbb C$
that contains the identity $z \mapsto z$ and the constant functions with integer values and is
closed under sums, products and $f \mapsto e^{f}$. No algorithm decides, for finitely many
$f_1, \ldots, f_k \in \mathcal E$ given as expressions (terms built from $z$ and integer constants by
$+$, $\cdot$ and $\exp$), whether some $z \in \mathbb C$ satisfies
$f_1(z) = \cdots = f_k(z) = 0$.

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Diophantine equations reduce to common zeros of exponential expressions](diophantine-equations-reduce-to-common-zeros-of-exponential-expressions.md): the reduction.
- [Hilbert's tenth problem over the integers is undecidable](../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-z.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Remarks

The source's claims beyond the statement above.

Assuming Schanuel's conjecture, Macintyre and Wilkie showed that the first-order theory of the real
field with the exponential function is decidable (Poonen's survey, Section 9.1.2, the paragraph before Remark 9.1).

## Sources

- Andrew Adler, "Some recursively unsolvable problems in analysis", *Proceedings of the American Mathematical Society* 22(2), 1969, pp. 523–526, <https://doi.org/10.1090/S0002-9939-1969-0248020-7>: Theorem 1 (not read; unverified).
- B. Poonen, "Undecidable problems: a sampler", in *Interpreting Gödel: Critical Essays* (J. Kennedy, ed.), Cambridge University Press, 2014, pp. 211–241, <https://doi.org/10.1017/CBO9780511756306.015>; read as arXiv:1204.0299v2, <https://arxiv.org/abs/1204.0299v2>: Remark 9.1 in Section 9.1.2 ("Adjoining the exponential function") of that version.
