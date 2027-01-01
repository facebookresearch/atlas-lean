# Piece-wise linear TGD undecidability

Certain answering of conjunctive queries under [piece-wise linear sets of TGDs](../piece-wise-linear-sets-of-tgds.md) is undecidable already in data complexity: a single fixed piece-wise linear set of tuple-generating dependencies and a single fixed Boolean conjunctive query suffice.

By contrast, for warded sets of TGDs ($\mathsf{WARD}$), conjunctive query answering is EXPTIME-complete in combined complexity and PTIME-complete in data complexity (Proposition 3.2), and combining wardedness with piece-wise linearity ($\mathsf{WARD} \cap \mathsf{PWL}$, the logical core of the Vadalog system) brings the problem down to PSPACE-complete in combined complexity and NLOGSPACE-complete in data complexity (Theorem 4.2); the same bounds apply to intensionally linear sets of TGDs ($\mathsf{IL}$, Section 5). The undecidability of $\mathsf{CQAns}(\mathsf{PWL})$ establishes that piece-wise linear recursion alone does not suffice for decidable query answering without wardedness.

- [Unbounded rectangle tiling systems](unbounded-rectangle-tiling-system.md)
- [Tile rules for a Turing machine computation](machine-row-tiles.md)
- [Matching head and departure tiles in a machine row](machine-row-pairing.md)
- [Successive tile rows trace a Turing machine computation](machine-rows-simulate-steps.md)
- [Undecidability of unbounded rectangle tiling](undecidability-of-unbounded-rectangle-tiling.md)
- [The oblivious chase is a universal model and computes certain answers of conjunctive queries](oblivious-chase-computes-certain-answers-of-cqs.md)
- [Database of a tiling system](tiling-system-database.md)
- [Polynomial-time construction of the tiling database](tiling-database-in-polynomial-time.md)
- [Row and candidate tiling TGDs](row-and-candidate-tiling-tgds.md)
- [The row and candidate tiling TGDs are piece-wise linear](tiling-tgds-are-piece-wise-linear.md)
- [Boolean finish query for candidate tilings](tiling-finish-query.md)
- [Tiling rules with marked row extensions](tiling-rules-with-marked-row-extensions.md)
- [Piece-wise linearity of the marked tiling rules](piece-wise-linearity-of-the-marked-tiling-rules.md)
- [A tiling forces the finish query](a-tiling-forces-the-finish-query.md)
- [Word model for the marked tiling rules](word-model-for-the-marked-tiling-rules.md)
- [Unbounded rectangle tiling reduces to query answering under piece-wise linear TGDs](tiling-database-reduction-for-the-finish-query.md)
- [Conjunctive query answering under piece-wise linear TGDs is undecidable](cqans-under-piece-wise-linear-tgds-is-undecidable.md)

## Sources

- Gerald Berger, Georg Gottlob, Andreas Pieris and Emanuel Sallinger, "The Space-Efficient Core of Vadalog", *ACM Transactions on Database Systems* 47(1), pp. 1-46, 2022, doi:[10.1145/3488720](https://doi.org/10.1145/3488720); read in the Oxford Research Archive author manuscript (<https://ora.ox.ac.uk/objects/uuid:2568901e-56c9-40f3-bb90-e4964e601411/files/sn009w3415>, 46 pp., March 2022): Section 3, Proposition 3.2 (p. 8); Section 4, Definition 4.1 and Theorem 4.2 (p. 10); Section 5, Theorem 5.1 (pp. 21-23).
- Gerald Berger, Georg Gottlob, Andreas Pieris and Emanuel Sallinger, "The Space-Efficient Core of Vadalog", *Proceedings of the 38th ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2019)*, pp. 270-284, 2019, doi:[10.1145/3294052.3319688](https://doi.org/10.1145/3294052.3319688); read in the Oxford Research Archive copy (<https://ora.ox.ac.uk/objects/uuid:4488ed95-c2b4-40cc-9ff2-ac97d10b0c23/files/mfcbb7ec2af4be7620b1a42ff6fdb25f8>, 12 pp.): Section 3, Proposition 3.2 (p. 4); Section 4, Definition 4.1 and Theorem 4.2 (p. 5); Section 5, Theorem 5.1 (p. 10); and in arXiv:1809.05951v1 (<https://arxiv.org/abs/1809.05951v1>): Proposition 3.2 (p. 4), Definition 4.1 and Theorem 4.2 (p. 5), Section 5 and Theorem 5.1 (pp. 9-10).
