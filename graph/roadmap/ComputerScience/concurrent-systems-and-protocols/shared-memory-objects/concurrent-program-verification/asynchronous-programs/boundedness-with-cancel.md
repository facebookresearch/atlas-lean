# Boundedness is undecidable for asynchronous programs with cancel

Given an asynchronous program with cancel, it is undecidable whether there exists a natural number $B$ such that every configuration reachable from the initial configuration has at most $B$ pending handler instances in total. The bound may be zero and is not part of the input.

The program is given by its finite data, including a context-free grammar with a designated nonterminal for each handler, a regular grammar for the global states and an initial buffer listing handler names with binary multiplicities. The handler grammar uses right sides consisting of two nonterminals, one terminal or the empty word.

## Depends on

- [Asynchronous program](async-program.md)
- [Letters of an asynchronous program with cancel](cancel-letter.md)
- [Language generated from a nonterminal](../../../../../TheoryOfComputation/automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/language-from.md)
- [Regular grammar of an asynchronous program](regular-grammar.md)
- [Asynchronous programs with cancel](asynchronous-programs-with-cancel.md)
- [Initial configuration](init.md)
- [Reachable configurations](reachable.md)
- [Boundedness](is-bounded.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Reset-net boundedness reduces to buffer boundedness with cancel](reset-net-to-buffer-boundedness.md)
- [Boundedness is undecidable for reset nets](reset-net-boundedness-is-undecidable.md)

## Sources

- Pierre Ganty and Rupak Majumdar, *Algorithmic Verification of Asynchronous Programs*, [arXiv:1011.0551v3](https://arxiv.org/abs/1011.0551v3) (2011), §§3.1, 3.2 (including Assumption 1) and 4.1 (alphabets, grammars and multiset encoding), Definition 4.6 and §7.1 (problems with cancel), and §7.5, Theorem 7.8(3) (boundedness). Journal edition: [ACM TOPLAS 34(1), Article 6, 2012](https://doi.org/10.1145/2160910.2160915) (not read; unverified).
