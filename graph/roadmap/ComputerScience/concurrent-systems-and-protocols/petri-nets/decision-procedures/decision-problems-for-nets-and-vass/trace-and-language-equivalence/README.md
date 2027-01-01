# Trace and language equivalence

A trace records the labels of a finite firing sequence from the initial marking. For language equivalence each net also has a designated final marking, and only sequences ending at that marking count.

Esparza and Nielsen report three undecidability results for labeled Petri nets.
The first covers both equivalence problems for arbitrary ordinary nets
(Hack, with another proof by Araki and Kasami). The reductions below
use a two-register program to compare trace sets, then encode the
traces of each net as words accepted at a single final marking.

- [Pair codes for trace and language equivalence of labeled Petri nets](labeled-net-pair-codes.md)
- [A two-register program recognizing failure of marking equivalence](marking-inequivalence-by-a-two-register-program.md)
- [Marking equivalence reduces to trace equivalence](marking-equivalence-reduces-to-trace-equivalence.md)
- [Trace equivalence of labeled Petri nets is undecidable](trace-equivalence-is-undecidable.md)
- [Encoding traces as languages with an exact final marking](traces-as-exact-final-marking-languages.md)
- [Language equivalence of labeled Petri nets is undecidable](language-equivalence-is-undecidable.md)

The other two results restrict the number of unbounded places.

- [Trace equivalence is undecidable with at most two unbounded places per net](trace-equivalence-with-two-unbounded-places.md) (Jančar)
- [Language equivalence is undecidable with one unbounded place in one net and none in the other](language-equivalence-with-one-unbounded-place.md) (Valk and Vidal-Naquet)

For *unlabeled* nets, meaning that the labeling of each net is injective, both problems are decidable (Hack). The 1994 survey reported the trace equivalence problem for labeled nets with exactly one unbounded place as open at the time.

## Sources

- Javier Esparza and Mogens Nielsen, "Decidability issues for Petri nets: a survey", *Journal of Information Processing and Cybernetics (EIK)* 30(3):143–160, 1994; read as arXiv:2411.01592v1, <https://arxiv.org/abs/2411.01592v1>: Section 2 (labeled nets, trace sets and languages) and Section 4, paragraph "Trace and language equivalences", of arXiv:2411.01592v1, which states all three clauses with their attributions.
