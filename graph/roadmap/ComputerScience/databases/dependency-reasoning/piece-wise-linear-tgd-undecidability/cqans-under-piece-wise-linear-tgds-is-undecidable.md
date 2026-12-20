# Conjunctive query answering under piece-wise linear TGDs is undecidable

There exist a finite [piece-wise linear](../piece-wise-linear-sets-of-tgds.md) set $\Sigma$ of tuple-generating dependencies and a Boolean conjunctive query $q$ such that no algorithm decides, given a finite database $D$, whether the empty tuple $()$ belongs to the certain answers $\mathrm{cert}(q, D, \Sigma)$. Consequently, $\mathsf{CQAns}(\mathsf{PWL})$ is undecidable in data complexity.

## Depends on

- [Piece-wise linear sets of TGDs](../piece-wise-linear-sets-of-tgds.md)
- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)
- [Answers of a conjunctive query](../../conjunctive-queries-and-join-processing/conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The unbounded rectangle tiling problem is undecidable](unbounded-rectangle-tiling-is-undecidable.md)
- [Unbounded rectangle tiling reduces to query answering under piece-wise linear TGDs](unbounded-rectangle-tiling-reduces-to-pwl-cqans.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Remarks

The source's claims beyond the statement above. For warded sets of TGDs ($\mathsf{WARD}$), $\mathsf{CQAns}(\mathsf{WARD})$ is EXPTIME-complete in combined complexity and PTIME-complete in data complexity (TODS 2022, Section 3, Proposition 3.2, p. 8; PODS 2019, ORA copy, Section 3, Proposition 3.2, p. 4; arXiv:1809.05951v1, p. 4). For sets that are both warded and piece-wise linear ($\mathsf{WARD} \cap \mathsf{PWL}$), $\mathsf{CQAns}(\mathsf{WARD} \cap \mathsf{PWL})$ is PSPACE-complete in combined complexity and NLOGSPACE-complete in data complexity (TODS 2022, Section 4, Theorem 4.2, p. 10; PODS 2019, ORA copy, Section 4, Theorem 4.2, p. 5; arXiv:1809.05951v1, p. 5), and the same bounds hold for intensionally linear sets of TGDs ($\mathsf{IL}$, TODS 2022, Section 5, p. 21; PODS 2019, ORA copy, Section 5, p. 10; arXiv:1809.05951v1, p. 9).

## Sources

- Gerald Berger, Georg Gottlob, Andreas Pieris and Emanuel Sallinger, "The Space-Efficient Core of Vadalog", *ACM Transactions on Database Systems* 47(1), pp. 1-46, 2022, doi:[10.1145/3488720](https://doi.org/10.1145/3488720); read in the Oxford Research Archive author manuscript (<https://ora.ox.ac.uk/objects/uuid:2568901e-56c9-40f3-bb90-e4964e601411/files/sn009w3415>, 46 pp., March 2022): Section 2, pp. 5-6 ($\mathsf{CQAns}(\Sigma, q(\bar x))$ and data complexity); Section 3, Proposition 3.2 (p. 8); Section 4, Theorem 4.2 (p. 10); Section 5, Theorem 5.1 (pp. 21-23).
- Gerald Berger, Georg Gottlob, Andreas Pieris and Emanuel Sallinger, "The Space-Efficient Core of Vadalog", *Proceedings of the 38th ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2019)*, pp. 270-284, 2019, doi:[10.1145/3294052.3319688](https://doi.org/10.1145/3294052.3319688); read in the Oxford Research Archive copy (<https://ora.ox.ac.uk/objects/uuid:4488ed95-c2b4-40cc-9ff2-ac97d10b0c23/files/mfcbb7ec2af4be7620b1a42ff6fdb25f8>, 12 pp.): Section 3, Proposition 3.2 (p. 4); Section 4, Theorem 4.2 (p. 5); Section 5, Theorem 5.1 (p. 10); and in arXiv:1809.05951v1 (<https://arxiv.org/abs/1809.05951v1>): Proposition 3.2 (p. 4), Theorem 4.2 (p. 5), Section 5 and Theorem 5.1 (pp. 9-10).
