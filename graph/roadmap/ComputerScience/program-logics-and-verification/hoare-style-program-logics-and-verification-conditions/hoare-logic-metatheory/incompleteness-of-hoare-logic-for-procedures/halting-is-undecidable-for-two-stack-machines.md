# Halting is undecidable for two-stack machines

No algorithm decides, given a two-stack machine and its input, whether the machine halts.
The machine has finite control and two unbounded stacks over a finite alphabet. It can inspect
the tops of the stacks. A push adds a symbol to the top of the chosen stack; a pop removes the
most recently pushed symbol still on that stack.

## Depends on

- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Specify the two-stack instruction set, including how input is supplied, how the bottom of a stack
is distinguished and what counts as halting. State the simulation of a single-tape machine with
these conventions. Geitz's construction keeps the scanned symbol on top of one stack and the
symbol immediately to its left on top of the other. The halting reduction and the coroutine
simulation must use the same two-stack model.

## Sources

- E. M. Clarke Jr., [Programming Language Constructs for Which It Is Impossible To Obtain Good Hoare Axiom Systems](https://www.cs.cmu.edu/afs/cs.cmu.edu/user/emc/www/papers/Papers%20In%20Refereed%20Journals/79_impossible_hoareaxiom.pdf), *Journal of the ACM* 26(1):129–147, 1979, §8, proof of Lemma 8.1, pp. 144–145 (invokes two-stack halting undecidability and gives examples of stack instructions).
- B. Geitz, [Other Automata](https://cs.oberlin.edu/~bob/cs383.spring17/Class%20Examples%20and%20Notes/April/April%2010/Other%20Models.pdf), Oberlin College, CSCI 383 class notes, April 10, 2017, slides 2–4, second theorem on slide 3 and its proof (simulation of a Turing machine by a two-stack pushdown automaton).
