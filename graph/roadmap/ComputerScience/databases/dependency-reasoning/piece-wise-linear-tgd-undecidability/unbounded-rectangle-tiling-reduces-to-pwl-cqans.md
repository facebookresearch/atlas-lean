# Unbounded rectangle tiling reduces to query answering under piece-wise linear TGDs

There exist a finite [piece-wise linear](../piece-wise-linear-sets-of-tgds.md) set $\Sigma$ of tuple-generating dependencies and a Boolean conjunctive query $q$ such that the [unbounded rectangle tiling problem](unbounded-rectangle-tiling-system.md) $\mathsf{UnboundedTiling}$ is [many-one reducible](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to the fixed-program query-answering problem $\mathsf{CQAns}(\Sigma, q)$ (deciding, given a finite database $D$, whether $() \in \mathrm{cert}(q, D, \Sigma)$): there is a computable mapping sending each tiling system $\mathbb{T} = (T, L, R, H, V, a, b)$ to a finite database $D_{\mathbb{T}}$ such that $\mathbb{T}$ has a tiling if and only if $() \in \mathrm{cert}(q, D_{\mathbb{T}}, \Sigma)$.

## Depends on

- [Unbounded rectangle tiling systems](unbounded-rectangle-tiling-system.md)
- [Piece-wise linear sets of TGDs](../piece-wise-linear-sets-of-tgds.md)
- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)
- [Answers of a conjunctive query](../../conjunctive-queries-and-join-processing/conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [The oblivious chase is a universal model and computes certain answers of conjunctive queries](oblivious-chase-computes-certain-answers-of-cqs.md)

## Expansion

Berger, Gottlob, Pieris and Sallinger store a tiling system $\mathbb{T} = (T, L, R, H, V, a, b)$ in a database $D_{\mathbb{T}}$ using unary predicates $\mathrm{Tile}$, $\mathrm{Left}$, $\mathrm{Right}$, $\mathrm{Start}$, $\mathrm{Finish}$ and binary predicates $H$, $V$, and use fixed piece-wise linear TGDs to inductively generate horizontally valid rows (introducing fresh labeled nulls as row identifiers), pairs of vertically compatible rows ($\mathrm{Comp}$), and candidate tilings ($\mathrm{CTiling}$) whose bottom-left tile is checked by the Boolean conjunctive query $Q \leftarrow \mathrm{CTiling}(x, y), \mathrm{Finish}(y)$. The source states the correctness equivalence without proof (Lemma 5.2 in TODS 2022).

A further expansion needs verified lemmas for a concrete piece-wise linear set of TGDs proving: (1) piece-wise linearity of the rule set; (2) faithful induction on row length across single-tile and multi-tile rows so that $\mathrm{Comp}$ relates only equal-length vertically compatible rows; (3) enforcement of the left-border condition on the initial row as well as subsequent rows; and (4) the equivalence between existence of a tiling for $\mathbb{T}$ and $() \in q(\mathrm{chase}(D_{\mathbb{T}}, \Sigma))$.

## Remarks

The source's claims beyond the statement above. Berger, Gottlob, Pieris and Sallinger state that $D_{\mathbb{T}}$ is constructible in polynomial time in the size of $\mathbb{T}$ (TODS 2022, Section 5, Lemma 5.2(1), p. 23; PODS 2019, ORA copy, Section 5, p. 10; arXiv:1809.05951v1, Section 5, p. 10).

## Sources

- Gerald Berger, Georg Gottlob, Andreas Pieris and Emanuel Sallinger, "The Space-Efficient Core of Vadalog", *ACM Transactions on Database Systems* 47(1), pp. 1-46, 2022, doi:[10.1145/3488720](https://doi.org/10.1145/3488720); read in the Oxford Research Archive author manuscript (<https://ora.ox.ac.uk/objects/uuid:2568901e-56c9-40f3-bb90-e4964e601411/files/sn009w3415>, 46 pp., March 2022): Section 5, pp. 22-23, reduction construction and Lemma 5.2.
- Gerald Berger, Georg Gottlob, Andreas Pieris and Emanuel Sallinger, "The Space-Efficient Core of Vadalog", *Proceedings of the 38th ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2019)*, pp. 270-284, 2019, doi:[10.1145/3294052.3319688](https://doi.org/10.1145/3294052.3319688); read in the Oxford Research Archive copy (<https://ora.ox.ac.uk/objects/uuid:4488ed95-c2b4-40cc-9ff2-ac97d10b0c23/files/mfcbb7ec2af4be7620b1a42ff6fdb25f8>, 12 pp.): Section 5, p. 10; and in arXiv:1809.05951v1 (<https://arxiv.org/abs/1809.05951v1>): Section 5, pp. 9-10.
