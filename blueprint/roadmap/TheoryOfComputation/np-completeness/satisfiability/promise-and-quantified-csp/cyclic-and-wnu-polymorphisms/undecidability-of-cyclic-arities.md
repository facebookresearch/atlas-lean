# Undecidability for cyclic polymorphisms

Given a finite promise template $(\mathbb A,\mathbb B)$ with $|A|\le 3$, let $C$ be the set of primes $p$ for which $\mathrm{Pol}(\mathbb A,\mathbb B)$ contains a $p$-ary cyclic polymorphism. Each of the following is a separate undecidable decision problem:

1. Does $C$ contain every prime?
2. Is $C$ nonempty (equivalently, is there a cyclic polymorphism of **some** arity $n\ge 2$)?
3. Is the set of primes outside $C$ finite?
4. Is $C$ infinite?

## Proof

Given a machine and its input, make a machine that starts on a blank tape, writes the input, simulates the given computation and accepts exactly when it halts. On the grid template for this machine, the answer to question 1 is yes exactly when the computation does **not** halt. On the slice template, nonhalting gives no prime arities, whereas halting gives every sufficiently large prime arity. Since the primes are infinite, each of questions 2–4 thus tests halting. A decider for any one question would decide the halting problem. The prime-arity minor lemma gives the alternative formulation of question 2.

## Depends on

- [Cyclic polymorphisms](cyclic-polymorphism.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two tiling reductions to polymorphism existence](tiling-reductions.md)
- [Halting is undecidable](../../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [A cyclic polymorphism has a minor of prime arity](prime-arity-cyclic-minor.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070; arXiv:2504.04639v4, Theorem 1.2(1)(i–iv) in §3 and its proof in §§9.5.1–9.5.2.
