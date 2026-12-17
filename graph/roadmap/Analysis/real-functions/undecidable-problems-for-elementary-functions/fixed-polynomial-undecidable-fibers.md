# A fixed integer polynomial has an undecidable integer-root predicate

There exist a positive integer $n$ and a polynomial $p\in\mathbb Z[t,x_1,\ldots,x_n]$ for which no algorithm, on every input $a\in\mathbb Z$, terminates and correctly decides whether $p(a,x_1,\ldots,x_n)=0$ for some $(x_1,\ldots,x_n)\in\mathbb Z^n$. The polynomial and the number of unknowns are fixed; only $a$ is input.

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)

## Sources

- Bjorn Poonen, "Undecidable problems: a sampler", in Interpreting Gödel: Critical Essays, Cambridge University Press (2014), doi:10.1017/CBO9780511756306.015, arXiv:1204.0299v2, Section 3.2, Theorem 3.2; Section 8.1, Theorem 8.1 and the discussion following it; Section 9.1.3, opening of the proof sketch of Theorem 9.2.
