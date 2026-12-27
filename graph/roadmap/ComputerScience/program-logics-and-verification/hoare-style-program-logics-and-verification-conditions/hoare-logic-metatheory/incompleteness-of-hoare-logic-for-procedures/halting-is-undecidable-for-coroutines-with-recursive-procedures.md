# Halting is undecidable for coroutines with recursive procedures

Fix any interpretation $I$ whose domain is finite and has at least two elements. There is no
algorithm that decides, given a program in [Clarke's coroutine language](clarke-s-coroutine-language.md)
$L_{c,r}$, whether it terminates in $I$ from its initial values.

## Depends on

- [Clarke's coroutine language](clarke-s-coroutine-language.md)
- [Algol-like programs with procedure parameters](algol-like-programs-with-procedure-parameters.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable for two-stack machines](halting-is-undecidable-for-two-stack-machines.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

State the simulation for the machine model of the [two-stack halting problem](halting-is-undecidable-for-two-stack-machines.md):
an effective translation of a machine and its input into an $L_{c,r}$ program that terminates
in $I$ exactly when the machine halts on that input. Account for the initial stacks, the bottom
of each stack, how a halt finishes in the first routine, and how instruction labels are represented
when the program has more instructions than the domain has elements.

## Sources

- E. M. Clarke Jr., [Programming Language Constructs for Which It Is Impossible To Obtain Good Hoare Axiom Systems](https://www.cs.cmu.edu/afs/cs.cmu.edu/user/emc/www/papers/Papers%20In%20Refereed%20Journals/79_impossible_hoareaxiom.pdf), *Journal of the ACM* 26(1):129–147, 1979, §8, Lemma 8.1 and its proof, pp. 144–145, including cases (1)–(3) and Figure 3; §3, p. 134, for the instruction counter in the earlier queue simulation.
