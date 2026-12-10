# Undecidability for weak near-unanimity polymorphisms

Given a finite promise template $(\mathbb A,\mathbb B)$ with $|A|\le 3$, let $W$ be the set of integers $k\ge 3$ for which $\mathrm{Pol}(\mathbb A,\mathbb B)$ contains a $k$-ary WNU polymorphism. Each of the following is a separate undecidable decision problem:

1. Does $W$ contain every integer $k\ge 3$?
2. Is $W$ nonempty?
3. Are there only finitely many integers $k\ge 3$ outside $W$?
4. Is $W$ infinite?

## Proof

Simulate a given computation by a machine that starts on a blank tape and enters its accepting state precisely when that computation halts. Its grid template has WNUs at every arity $k\ge 3$ exactly when the machine never halts, so negating the first answer would decide halting. Its slice template has no WNUs in this range if the machine never halts, and has WNUs at every sufficiently large arity if it halts. The first case makes questions 2–4 all false; the second makes them all true. Thus a decider for even one of these questions would decide halting.

## Depends on

- [Weak near-unanimity polymorphisms](weak-near-unanimity-polymorphism.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two tiling reductions to polymorphism existence](tiling-reductions.md)
- [Halting is undecidable](../../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070; arXiv:2504.04639v4, Theorem 1.2(2)(i–iv) in §3 and its proof in §§9.4.1–9.4.2.
