# Unbounded rectangle tiling reduces to query answering under piece-wise linear TGDs

There exist a finite piece-wise linear set $\Sigma$ of tuple-generating dependencies, a Boolean conjunctive query $q$ and a computable map $F$ from tiling systems to finite databases such that, for every tiling system $\mathbb T=(T,L,R,H,V,a,b)$,

$$
\mathbb T\text{ admits a tiling}\quad\Longleftrightarrow\quad
()\in\mathrm{cert}(q,F(\mathbb T),\Sigma).
$$

Thus $F$ is a many-one reduction from $\mathsf{UnboundedTiling}$ to $\mathsf{CQAns}(\Sigma,q)$. For computability, use the list encodings of the tiling database page, listing relations in a fixed order for the chosen schema.

The left side asks for a rectangle of some positive width and height, with one allowed for either dimension. It requires the start and finish tiles at the left ends of the first and last rows, both border conditions on every row, and both adjacency conditions. On the right only the finite database varies; the empty tuple must answer $q$ in every model, not just every finite model.

## Depends on

- [Unbounded rectangle tiling systems](unbounded-rectangle-tiling-system.md)
- [Database of a tiling system](tiling-system-database.md) (encoding convention only)
- [Database instance](../../dependencies-and-the-chase/instance.md)
- [Query](../../conjunctive-queries-and-join-processing/conjunctive-queries/query.md)
- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)
- [Piece-wise linear sets of TGDs](../piece-wise-linear-sets-of-tgds.md)
- [Answers of a conjunctive query](../../conjunctive-queries-and-join-processing/conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Polynomial-time construction of the tiling database](tiling-database-in-polynomial-time.md)
- [Tiling rules with marked row extensions](tiling-rules-with-marked-row-extensions.md)
- [Piece-wise linearity of the marked tiling rules](piece-wise-linearity-of-the-marked-tiling-rules.md)
- [A tiling forces the finish query](a-tiling-forces-the-finish-query.md)
- [Word model for the marked tiling rules](word-model-for-the-marked-tiling-rules.md)
- [Boolean finish query for candidate tilings](tiling-finish-query.md)

## Expansion

Berger, Gottlob, Pieris and Sallinger (§5, TODS accepted manuscript, pp. 22-23; PODS accepted manuscript, p. 10) propose taking $F(\mathbb T)=D_{\mathbb T}$ from [Database of a tiling system](tiling-system-database.md) and $q$ from [Boolean finish query for candidate tilings](tiling-finish-query.md). The theorem does not prescribe either choice. The proposed [Row and candidate tiling TGDs](row-and-candidate-tiling-tgds.md) have two gaps to address:

- The initial $\mathrm{CTiling}$ rule checks $\mathrm{Start}$ but not $\mathrm{Left}$. The input need not satisfy $a\in L$. The first row must meet the left border condition even for a one-row rectangle.
- The singleton fact $\mathrm{Row}(c,c,s,s)$ uses the same identifier twice. The recursive $\mathrm{Comp}$ rule does not require either prefix identifier to differ from its current identifier. A proof by row length must enforce equal widths as well as vertical compatibility in every column.

Check the proposed rules against the cited manuscripts. For the reduction use $D_{\mathbb T}$ with empty lists for the five extra predicates of $\Sigma_*$ and use the same finish query. A tiling forces the query in every model. Conversely apply certainty to the word model, which need not be finite. No claim about soundness of $\Sigma_0$ is needed. A separate route through the chase would use [universality of the oblivious chase](oblivious-chase-computes-certain-answers-of-cqs.md).

## Remarks

The source's claims beyond the statement above. The TODS accepted manuscript, §5, Lemma 5.2(3), p. 23, asserts the displayed equivalence for the proposed database map, finish query and six rules $\Sigma_0$; the PODS accepted manuscript, §5, p. 10, makes the same assertion after the query. Neither passage proves that these particular witnesses work. Their correctness is not a premise of the existence claim. The separate syntactic assertion of Lemma 5.2(2) is [The row and candidate tiling TGDs are piece-wise linear](tiling-tgds-are-piece-wise-linear.md).

## Sources

- G. Berger, G. Gottlob, A. Pieris and E. Sallinger, *The Space-Efficient Core of Vadalog*, [Oxford accepted manuscript for TODS (2022)](https://ora.ox.ac.uk/objects/uuid:2568901e-56c9-40f3-bb90-e4964e601411/files/sn009w3415), §2, pp. 5-7 (fixed-program query answering, models and chase), and §5, pp. 22-23 (Theorem 5.1, the undecidability result; the reduction target, construction and Lemma 5.2(1)-(3)).
- The same authors and title, [Oxford accepted manuscript for PODS (2019)](https://ora.ox.ac.uk/objects/uuid:4488ed95-c2b4-40cc-9ff2-ac97d10b0c23/files/mfcbb7ec2af4be7620b1a42ff6fdb25f8), §5, p. 10 (Theorem 5.1, fixed program and query, and unnumbered correctness assertion).
- The same authors and title, [arXiv:1809.05951v1](https://arxiv.org/pdf/1809.05951v1), §5, pp. 9-10 (Theorem 5.1 on p. 9 and the proposed reduction on p. 10, for comparison only).
- The same authors and title, [ACM Transactions on Database Systems 47(1), 2022](https://doi.org/10.1145/3488720) (not read; unverified).
- The same authors and title, [ACM PODS 2019, pp. 270-284](https://doi.org/10.1145/3294052.3319688) (not read; unverified).
