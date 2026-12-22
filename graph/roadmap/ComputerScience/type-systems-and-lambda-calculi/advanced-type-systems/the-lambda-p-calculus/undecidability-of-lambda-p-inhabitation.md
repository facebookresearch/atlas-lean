# Inhabitation in λP is undecidable

In the pure type system λP, no algorithm decides the following problem. The input consists of a context $\Gamma$ and a type $B$ with $\Gamma\vdash B:*$. The question is whether there exists a term $M$ with $\Gamma\vdash M:B$. The context varies with the input; no term is supplied.

## Depends on

- [The calculus λP](the-calculus-lambda-p.md)
- [Contexts of pure type systems](../../calculus-of-constructions/ctx.md)
- [Pseudo-terms of pure type systems](../../calculus-of-constructions/tm-2.md)
- [The sorts of the λ-cube](../../calculus-of-constructions/cube-sort.md)
- [Typing in a pure type system](../../calculus-of-constructions/typing-2.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable for register programs with conditional decrement](halting-for-register-programs-with-conditional-decrement.md)
- [A register program halts exactly when its initial state type is inhabited](register-program-halting-iff-inhabitation.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- M. Bezem and J. Springintveld, [*A simple proof of the undecidability of inhabitation in λP*](https://doi.org/10.1017/S0956796800001969), *Journal of Functional Programming* 6(5), 1996, pp. 757–758 (inhabitation with a given context and the reduction from halting), Definition 2 on pp. 758–759 and Theorem 4 on p. 760 (the reduction uses targets of sort $*$).
- Also credited for the inhabitation statement: M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, University of Copenhagen lecture notes, May 1998, §10.6, Theorem 10.6.2 (not read; unverified).
