# Boolean finish query for candidate tilings

The fixed Boolean conjunctive query $q$ on the binary predicate $\mathrm{CTiling}$ and the unary predicate $\mathrm{Finish}$ is

$$
q() = \exists c\,\exists s\;\bigl(\mathrm{CTiling}(c,s)\land\mathrm{Finish}(s)\bigr).
$$

It tests the second component of a candidate tiling fact against the finish relation. The row identifier $c$ need not be a constant: both variables are existential, and the output tuple is empty. For a database $D$ and a set $\Sigma$ of TGDs, $()\in\mathrm{cert}(q,D,\Sigma)$ means that this test succeeds in every model of $D$ and $\Sigma$, including infinite models.

## Depends on

- [Database of a tiling system](tiling-system-database.md)
- [Row and candidate tiling TGDs](row-and-candidate-tiling-tgds.md)
- [Query](../../conjunctive-queries-and-join-processing/conjunctive-queries/query.md)
- [Answers of a conjunctive query](../../conjunctive-queries-and-join-processing/conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)
- [Piece-wise linear sets of TGDs](../piece-wise-linear-sets-of-tgds.md)

## Proof depends on

None.

## Sources

- G. Berger, G. Gottlob, A. Pieris and E. Sallinger, *The Space-Efficient Core of Vadalog*, [Oxford accepted manuscript for TODS (2022)](https://ora.ox.ac.uk/objects/uuid:2568901e-56c9-40f3-bb90-e4964e601411/files/sn009w3415), §2, pp. 5-6 (instances, query evaluation and certain answers), and §5, p. 23 (Boolean query before Lemma 5.2).
- The same authors and title, [Oxford accepted manuscript for PODS (2019)](https://ora.ox.ac.uk/objects/uuid:4488ed95-c2b4-40cc-9ff2-ac97d10b0c23/files/mfcbb7ec2af4be7620b1a42ff6fdb25f8), §5, p. 10 (Boolean query).
