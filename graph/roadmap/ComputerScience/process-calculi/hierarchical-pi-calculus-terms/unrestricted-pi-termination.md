# Undecidability of termination for unrestricted π-terms

The membership reduction uses the following premise. No algorithm halts on every plain monadic π-term $P$ from §2.1 of D'Osualdo and Ong and correctly decides whether $P$ terminates. The input is its finite syntax tree: choices and replication bodies are nonempty sums of prefixed terms, free channels have natural number identifiers and bound occurrences index their enclosing binders. There is no depth-boundedness promise.

## Depends on

- [Plain π-terms](term.md)
- [Annotated π-terms](proc.md)
- [Channel name in the π-calculus](../calculus/the-calculus-syntax-substitution-structural-cong/name.md)
- [Guarded choices](choice.md)
- [Prefixes](prefix.md)
- [Reduction](reduces.md)
- [Termination of a plain π-term](termination-of-plain-pi-terms.md)
- [Depth-bounded terms](depth-bounded.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

The source invokes Turing completeness without giving the simulation here. Specify an undecidable halting problem and a computable translation into the monadic grammar above. Verify the translation for guarded replication, with unfolding treated as structural congruence, and with silent steps allowed only for standalone $\tau$ prefixes as in Definition 2.

- On every nonhalting input, exhibit an infinite reduction of the translated term.
- On every halting input, show that **all** reductions of the translated term are finite. In particular, exclude infinite sequences of administrative steps, not just infinite runs of the simulated machine.

## Sources

- Emanuele D'Osualdo and C.-H. Luke Ong, [On Hierarchical Communication Topologies in the π-calculus](https://doi.org/10.1007/978-3-662-49498-1_7), ESOP 2016, LNCS 9632, Springer, pp. 149–175; read as [arXiv:1601.01725v2](https://arxiv.org/abs/1601.01725v2), in the numbering and pagination of that version: §2.1, pp. 5–8 (calculus), §2.3, Theorem 1, p. 11 (infinite-run question), and §3, proof of Theorem 4, p. 13 (unrestricted termination premise).
