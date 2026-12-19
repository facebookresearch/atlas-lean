# Global-state reachability with cancel reduces to reset-net coverability

Given an asynchronous program with cancel and a global state $d$ of the program, one can effectively construct an initialized reset net and a target marking that is coverable if and only if some finite run from the initial configuration ends in state $d$, with no restriction on the pending handlers.

The program is given by its finite data, including a context-free grammar with a designated nonterminal for each handler, a regular grammar for the global states and an initial buffer with binary multiplicities. The handler grammar uses right sides consisting of two nonterminals, one terminal or the empty word.

## Depends on

- [Asynchronous program](async-program.md)
- [Letters of an asynchronous program with cancel](cancel-letter.md)
- [Language generated from a nonterminal](../../../../../TheoryOfComputation/automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/language-from.md)
- [Regular grammar of an asynchronous program](regular-grammar.md)
- [Asynchronous programs with cancel](asynchronous-programs-with-cancel.md)
- [Initial configuration](init.md)
- [Reachable configurations](reachable.md)
- [Global-state reachability (safety)](global-state-reachable.md)
- [Petri nets with reset arcs](petri-nets-with-reset-arcs.md)

## Proof depends on

None.

## Sources

- Pierre Ganty and Rupak Majumdar, *Algorithmic Verification of Asynchronous Programs*, [arXiv:1011.0551v3](https://arxiv.org/abs/1011.0551v3) (2011), §§3.1, 3.2 (including Assumption 1) and 4.1 (alphabets, grammars and multiset encoding), Definition 4.6 and §7.1 (problems with cancel), §7.4, Construction 3 and Lemma 7.7, and §7.5, proof of Theorem 7.8(1) (reduction). Journal edition: [ACM TOPLAS 34(1), Article 6, 2012](https://doi.org/10.1145/2160910.2160915) (not read; unverified).
