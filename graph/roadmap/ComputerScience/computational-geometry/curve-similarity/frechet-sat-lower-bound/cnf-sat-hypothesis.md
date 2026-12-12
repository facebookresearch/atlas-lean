# The CNF-SAT hypothesis SETH′

SETH′ is the hypothesis that no algorithm decides whether a Boolean formula in conjunctive normal form with $N$ variables and $M$ clauses is satisfiable in time $O^*((2-\eta)^N)$ for any fixed $0<\eta<1$. Clause width is unrestricted. Each clause is given by two sets of variable indices, one for positive literals and one for negative literals; each signed literal occurs at most once per clause. The notation $O^*$ suppresses factors polynomial in $N$ and $M$. Bringmann distinguishes this hypothesis from SETH for bounded-width $k$-SAT: SETH′ is the weaker assumption.

## Depends on

- [Satisfiability of a CNF formula](../../../../Logic/propositional-logic/conjunctive-normal-form/cnfsat.md)
- [Strong Exponential Time Hypothesis for bounded-width SAT](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/exponential-time-hypothesis-and-strong.md)

## Proof depends on

None.

## Sources

- K. Bringmann, [*Why walking the dog takes time*](https://doi.org/10.1109/FOCS.2014.76), FOCS 2014, pp. 661–670; [full version](https://arxiv.org/abs/1404.1448v2), §1, “Strong Exponential Time Hypothesis” and Hypothesis SETH′; §2, “Satisfiability” (the clause convention).
