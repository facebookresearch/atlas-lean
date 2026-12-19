# Global-state reachability is decidable for asynchronous programs with cancel

There is an algorithm that takes an asynchronous program with cancel and one of its global states $d$ and decides whether a finite run from the initial configuration ends in state $d$. Only the state is prescribed, not the final buffer. The run may have length zero.

The input specifies the handler languages by a context-free grammar with a nonterminal for each handler and the global state changes by a regular grammar. The initial buffer lists handler names with their multiplicities in binary. The handler grammar uses right sides consisting of two nonterminals, one terminal or the empty word.

## Depends on

- [Asynchronous program](async-program.md)
- [Letters of an asynchronous program with cancel](cancel-letter.md)
- [Language generated from a nonterminal](../../../../../TheoryOfComputation/automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/language-from.md)
- [Regular grammar of an asynchronous program](regular-grammar.md)
- [Asynchronous programs with cancel](asynchronous-programs-with-cancel.md)
- [Initial configuration](init.md)
- [Reachable configurations](reachable.md)
- [Global-state reachability (safety)](global-state-reachable.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Global-state reachability with cancel reduces to reset-net coverability](safety-to-reset-net-coverability.md)
- [Coverability is decidable for reset nets](reset-net-coverability-is-decidable.md)

## Sources

- Pierre Ganty and Rupak Majumdar, *Algorithmic Verification of Asynchronous Programs*, [arXiv:1011.0551v3](https://arxiv.org/abs/1011.0551v3) (2011), §§3.1, 3.2 (including Assumption 1) and 4.1 (alphabets, grammars and multiset encoding), Definition 4.6 and §7.1 (problems with cancel), and §7.5, Theorem 7.8(1) (safety). Journal edition: [ACM TOPLAS 34(1), Article 6, 2012](https://doi.org/10.1145/2160910.2160915) (not read; unverified).
