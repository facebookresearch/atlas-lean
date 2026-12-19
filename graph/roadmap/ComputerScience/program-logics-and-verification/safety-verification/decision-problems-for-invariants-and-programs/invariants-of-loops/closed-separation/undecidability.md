# Closed semilinear separating invariants for nine 3×3 matrices are undecidable

A program has one control location and nine unguarded self-loops. From a state $z\in\mathbb C^3$ it may move to any $A_i z$ with $1\le i\le 9$. The input consists of the nine $3\times 3$ matrices, an initial column $x$ and a forbidden column $y$, both of length three, all with complex algebraic entries.

No multi-stack machine decides whether there is a topologically closed set $I\subseteq\mathbb C^3$ such that

$$
x\in I,\qquad y\notin I,\qquad A_i I\subseteq I\quad(1\le i\le 9)
$$

and $I$ is semilinear: in the six real and imaginary coordinates it is a finite Boolean combination of linear inequalities with real algebraic coefficients. Undecidability already holds for rational matrices with $x=(0,1,1)^T$ and $y=0$.

**Coding convention.** A positive integer in binary has initial bit $1$ followed by the records for $A_1,\ldots,A_9$ in row order, then $x,y$ in coordinate order. Use $1^n0$ for a natural field $n$, and prefix an integer magnitude with a sign bit ($1$ for negative, no negative zero). A rational is a signed numerator and a positive denominator in lowest terms. In the rational restriction use these fractions directly and require the specified points.

In the general problem each entry has a primitive irreducible integer polynomial of positive degree and positive leading coefficient (natural degree then signed coefficients in ascending order), followed by four rationals $a,b,c,d$ with $a<b$ and $c<d$ giving an isolating rectangle. The entry is the unique root in $[a,b]\times[c,d]$ in the complex plane and must be interior. Reject the code $0$, malformed or incomplete records and trailing bits.

## Depends on

- [Instance](../instance.md)
- [Semilinear invariant problem](../semilinear-invariant-problem.md)
- [Is Complex Semilinear](../is-complex-semilinear.md)
- [Is Separating Invariant](../is-separating-invariant.md)
- [Has Closed Separating Invariant](../has-closed-separating-invariant.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Infinite correspondence for nine pairs of nonempty binary words is undecidable](nonempty-binary-infinite-correspondence.md)
- [Failure of infinite correspondence reduces to closed separation](reduction.md)
- [Decidability by multi-stack machines is closed under complement](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)
- [Decidability transfers along mapping reductions](../../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Sources

- Nathanaël Fijalkow, Engel Lefaucheux, Pierre Ohlmann, Joël Ouaknine, Amaury Pouly and James Worrell, *On the Monniaux Problem in Abstract Interpretation*, authors’ [arXiv:1907.08257v1](https://arxiv.org/pdf/1907.08257v1) (2019), §§2.1–2.2, pp. 5–6 (algebraic data and semilinearity), §3 and Theorem 8, pp. 6–7 (problem and undecidability), §4.1, pp. 10–12 (nonempty binary words, rational matrices and fixed points). The [arXiv listing](https://arxiv.org/abs/1907.08257v1) links the [SAS 2019 proceedings chapter](https://doi.org/10.1007/978-3-030-32304-2_9), *Static Analysis*, LNCS 11822, pp. 162–180 (not read; unverified).
- Vesa Halava and Tero Harju, [*Undecidability of infinite Post correspondence problem for instances of size 9*](https://www.numdam.org/item/10.1051/ita:2006039.pdf), *RAIRO Theoretical Informatics and Applications* 40 (2006), §3, Lemma 2 and Corollary 2, pp. 555–556 (nine-letter source problem and morphism construction).
