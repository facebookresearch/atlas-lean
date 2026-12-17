# Tape-boundedness of deterministic Turing machines is undecidable

Consider a deterministic single-tape Turing machine $T$ with a finite state set, a designated initial state, and a finite tape alphabet containing a blank symbol. Its partial transition table specifies, for each state and scanned symbol for which an instruction is defined, the next state, the symbol to write, and a head displacement in $\{-1,0,1\}$. The tape cells are indexed by $\mathbb{Z}$. On a finite input word $w$ of nonblank symbols, the head starts at cell $0$, the word occupies consecutive cells starting at $0$, and every other cell is blank. The computation ends when no instruction applies. The computation is *tape-bounded* if there is an integer $B \ge 0$ such that every head position in the computation, including its initial position, belongs to $[-B,B]$. No decision algorithm, given $T$ and $w$, determines whether the computation is tape-bounded.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- Babak Bagheri Hariri, Diego Calvanese, Giuseppe De Giacomo, Alin Deutsch and Marco Montali, "Verification of relational data-centric dynamic systems with external services", Proceedings of the 32nd ACM SIGMOD-SIGACT-SIGART Symposium on Principles of Database Systems (PODS 2013), pp. 163–174, 2013, doi:10.1145/2463664.2465221; arXiv:1203.0024v1, Appendix C.4, opening paragraph of the proof of Theorem 5.5.
