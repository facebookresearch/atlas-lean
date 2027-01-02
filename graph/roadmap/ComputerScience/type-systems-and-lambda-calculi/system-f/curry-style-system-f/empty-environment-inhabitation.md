# System F inhabitation in the empty environment

The target is undecidability of the following problem: given a System F type
$B$, does some term $M$ satisfy $\varnothing\vdash M:B$? Closure here concerns
term variables. Use the Church-style typing rules and the binary input convention
for [System F inhabitation with assumptions](inhabitation-with-assumptions.md),
requiring the assumption list to be empty and rejecting all other codes.

Under the [Curry–Howard correspondence for second-order propositional logic](curry-howard-correspondence-for-second-order-logic.md)
the question asks whether $B$ is a theorem of second-order intuitionistic
propositional logic using only $\forall$ and $\to$.

## Depends on

- [System F inhabitation with assumptions](inhabitation-with-assumptions.md)
- [Scoped types of pure System F](../scoped-pure-system-f/ty.md)
- [Scoped terms of pure System F](../scoped-pure-system-f/tm.md)
- [Term variable contexts of System F](../scoped-pure-system-f/ctx.md)
- [Extrinsic typing of pure System F terms](../the-five-typing-rules-of-pure-system-f/typing.md)
- [Second-order intuitionistic propositional logic](second-order-intuitionistic-propositional-logic.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Curry–Howard correspondence for second-order propositional logic](curry-howard-correspondence-for-second-order-logic.md)
- [Undecidability of second-order intuitionistic sequents with implication and universal quantification](undecidable-second-order-sequents.md)
- [Term renaming preserves typing](../the-five-typing-rules-of-pure-system-f/rename.md) — weakening into the assumption context.
- [Binary codes of natural numbers in a tape alphabet are primitive recursive](../../../../TheoryOfComputation/equivalence-of-models/single-tape-machines-decide-the-recursive-predic/primrec-map-encode-nat.md) — input bits.
- [Reading a unary length prefix](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/read-unary-length.md) — assumption count and variable names.
- [Value of a little-endian bit list](../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/bits-val.md) — output number.
- [Recursive functions are Turing-computable](../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/tm2-computable-of-computable.md) — multi-stack implementation.
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

For assumptions $A_1,\ldots,A_m$ and goal $B$ in the $\{\forall,\to\}$ fragment,
give the equivalence between derivability of $B$ from the set of listed assumptions
and theoremhood of the right-associated implication $A_1\to\cdots\to A_m\to B$
(allow repetitions and take $B$ for $m=0$). Establish computability of the map
from sequent codes to empty-list codes of these formulas, sending malformed inputs
to $0$.

## Sources

- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, University of Copenhagen lecture notes, May 1998: logic target, §12.2, Theorem 12.2.8 (not read; unverified); inhabitation target, Corollary 12.3.6 (not read; unverified).
- A. Dudenhefner and J. Rehof, [*A Simpler Undecidability Proof for System F Inhabitation*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol130-types2018/LIPIcs.TYPES.2018.2/LIPIcs.TYPES.2018.2.pdf), TYPES 2018, LIPIcs 130 (2019), §1, p. 2:1, for the theoremhood formulation and the attribution to Löb (1976); §2, Problem 6 and Proposition 7, p. 2:3, for the correspondence with a supplied environment. The coding convention is as above.
