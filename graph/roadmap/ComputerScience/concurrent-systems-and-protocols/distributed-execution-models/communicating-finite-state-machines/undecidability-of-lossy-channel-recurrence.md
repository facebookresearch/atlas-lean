# Undecidability of recurrence in lossy channel systems

The recurrent state problem for lossy channel systems is undecidable by
multi-stack machines. The two-channel case is already undecidable, as are
$2$-RSP and $1$-RSP (at most two channels and at most one, respectively).
The question is whether **one** computation visits the designated control
state infinitely often, not whether a finite path reaches it.

## Depends on

- [Lossy channel systems](lossy-channel-systems.md)
- [The recurrent state problem for lossy channel systems](lossy-channel-recurrent-state-problem.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The conjugate Post correspondence problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/conjugate-post-correspondence-problem-is-undecidable.md)
- [Cyclic correspondence and recurrence in the two-channel checker](two-channel-cyclic-correspondence-checker.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

- Establish undecidability for nonempty lists of pairs of nonempty words, or extend the two-channel reduction to cover empty words and the empty list.
- Give the total reduction to one channel, specifying where each simulated receive ends and proving that rotation, message loss and deadlock preserve and reflect recurrence.

## Sources

- Parosh Aziz Abdulla and Bengt Jonsson, [*Undecidable verification problems for programs with unreliable channels*](https://www.it.uu.se/research/docs/fm/apv/publications/files/icalp94_ic.ps), *Information and Computation* 130(1) (1996), 71–90, doi:10.1006/inco.1996.0083 (not read; unverified), read in the copy that the authors' archive lists for this article, a revised research report with its own page numbers: §§4.3–4.5, pp. 11–16. Theorem 4.5 credits Ruohonen for cyclic correspondence; Theorem 4.6 and Corollary 4.7 give the two-channel construction and the general claim; §4.5 and Theorem 4.8 give the channel bounds and the rotation argument.
- Parosh Aziz Abdulla and Bengt Jonsson, [*Undecidable verification problems for programs with unreliable channels*](https://www.it.uu.se/research/docs/fm/apv/publications/files/icalp94.ps), ICALP 1994, LNCS 820, 316–327, doi:10.1007/3-540-58201-0_78 (not read; unverified), read in the authors' copy: §4, Theorems 4.1 and 4.2, Corollary 4.3 and Theorem 4.4 for the corresponding statements and proof outlines.
