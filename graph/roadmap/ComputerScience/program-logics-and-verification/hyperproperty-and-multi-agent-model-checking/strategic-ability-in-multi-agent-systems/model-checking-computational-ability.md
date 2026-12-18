# Model checking computational ability

For a coalition $A$, an LTL objective $\varphi$ and a time class $\mathcal C$, the *uniform* model-checking problem asks whether $A$ has uniform $\mathcal C$-ability for $\varphi$ in a given model template. The *adaptive* problem asks instead for adaptive $\mathcal C$-ability. The input specifies the template by a terminating Turing machine with one input tape and one output tape: on index $k$ it writes the explicit game $M_k$. The other data are $\varphi$, $A$ and $\mathcal C$. The strategies are quantified over, not supplied.

**Input convention for fixed classes.** With $\mathcal C$ fixed, encode just the triple of generator, formula and coalition. Use the binary indices and delimited lists of the template representation, with the following conventions for this page:

- Index games by $k=1,2,\ldots$ in binary, allowing repetitions. Represent a singleton by a generator returning the same game at every index.
- Give the generator by a list of its states, tape alphabet, initial state, halting states, blank symbol, tape roles and transition table. Number states and symbols from zero and list the tapes in order (input, output, then work tapes). Order rows by state and scanned symbols; each row lists that key, the new state, symbols written and head moves (left, stay and right numbered in that order).
- Encode a formula as a tree of lists. The first entry tags an atom, truth $\top$, negation, conjunction, next or strong until, numbered in that order from zero. An atom tag is followed by the atom index, a truth tag by nothing and each other tag by its ordered subtrees. List the members of $A$ by increasing index, allowing the empty list.
- For the decider, turn the delimited triple into a binary numeral by replacing `0`, `1` and `#` by `00`, `01` and `10`, respectively, and prefixing the result with `1`.

The problem is on valid descriptions: the generator must terminate and present a family with common players and vocabularies, the formula must use the prescribed proposition names and $A$ must be a subset of the players. This page uses the promise version of decidability by multi-stack machines. A decider is a multi-stack Turing machine that halts on the binary code of every valid triple and outputs $1$ exactly for yes-instances. Its behaviour on all other inputs is unrestricted.

## Depends on

- [Model templates for computational strategies](model-templates-for-computational-strategies.md)
- [Uniform computational ability](uniform-computational-ability.md)
- [Adaptive computational ability](adaptive-computational-ability.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- Catalin Dima and Wojciech Jamroga, *Computationally Feasible Strategies*, AAMAS 2023, version read: [arXiv:2310.17234v1](https://arxiv.org/pdf/2310.17234v1), §2 (PDF p. 2, grammar); §3.2, Remark 1 (PDF p. 3, indices and lists); §5.1, Definition 5.1 and the paragraph following it (PDF p. 6, inputs and both questions); §§5.2–5.3, Theorems 5.2 and 5.3 (PDF pp. 6–7, fixed classes and singleton templates).
