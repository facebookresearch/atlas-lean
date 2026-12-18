# Configuration reachability is undecidable for asynchronous programs with cancel

No algorithm decides the following problem. The input is an asynchronous program with cancel, a global state $d$ and a multiset $m$ of its handler names. Does some finite run from the initial configuration end in state $d$ with pending multiset exactly $m$?

The input gives a context-free grammar with a designated nonterminal for each handler and a regular grammar for the global states. Multisets, including the initial buffer and the target $m$, are given by handler names with binary counts. Both the initial and target buffers may be empty. The handler grammar uses right sides consisting of two nonterminals, one terminal or the empty word.

## Depends on

- [Asynchronous program](async-program.md)
- [Letters of an asynchronous program with cancel](cancel-letter.md)
- [Language generated from a nonterminal](../../../../../TheoryOfComputation/automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/language-from.md)
- [Regular grammar of an asynchronous program](regular-grammar.md)
- [Asynchronous programs with cancel](asynchronous-programs-with-cancel.md)
- [Initial configuration](init.md)
- [Reachable configurations](reachable.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Reset-net reachability reduces to configuration reachability with cancel](reset-net-to-configuration-reachability.md)
- [Reachability for Petri nets with two reset, transfer or doubling arcs is undecidable](../../../petri-nets/decision-procedures/decision-problems-for-nets-and-vass/extended-nets-and-affine-vass/reachability-with-two-reset-or-transfer-arcs.md)

## Sources

- Pierre Ganty and Rupak Majumdar, *Algorithmic Verification of Asynchronous Programs*, [arXiv:1011.0551v3](https://arxiv.org/abs/1011.0551v3) (2011), §§3.1, 3.2 (including Assumption 1) and 4.1 (alphabets, grammars and multiset encoding), Definition 4.6 and §7.1 (problems with cancel), §5.1 (binary multiset counts), §7.3, Theorem 7.4 (reset-net reachability), and §7.5, Theorem 7.8(2) (configuration reachability). Journal edition: [ACM TOPLAS 34(1), Article 6, 2012](https://doi.org/10.1145/2160910.2160915) (not read; unverified).
- Catherine Dufourd, Alain Finkel and Philippe Schnoebelen, [*Reset nets between decidability and undecidability*](https://www.lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/DFS-icalp98.pdf), ICALP 1998, LNCS 1443, pp. 103-115, §7, Theorem 11 (undecidability of the reset-net problem already with two reset arcs).
