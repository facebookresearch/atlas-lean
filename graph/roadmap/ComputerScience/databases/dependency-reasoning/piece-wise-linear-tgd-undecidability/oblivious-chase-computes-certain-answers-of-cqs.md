# The oblivious chase is a universal model and computes certain answers of conjunctive queries

Let $D$ be a finite database (a finite set of facts over a relational schema, with constants drawn from a countably infinite set $\mathbf{C}$) and let $\Sigma$ be a finite set of tuple-generating dependencies without constants or nulls, as in [piece-wise linear sets of TGDs](../piece-wise-linear-sets-of-tgds.md). Let $I_0, I_1, \dots$ be a (possibly infinite) fair [oblivious chase](../chase-termination/oblivious-and-semi-oblivious-chase.md) sequence for $D$ under $\Sigma$: $I_0 = D$, each step $I_i \to I_{i+1}$ applies a trigger $(\sigma, h)$ (where $\sigma \in \Sigma$ and $h$ is a homomorphism from the body of $\sigma$ to $I_i$) by adding $h'(\mathrm{head}(\sigma))$ for an extension $h'$ of $h$ restricted to the frontier of $\sigma$ that maps the existentially quantified variables of $\sigma$ injectively to fresh labeled nulls not occurring in $I_i$, no trigger $(\sigma, h)$ is applied more than once, and every trigger on any $I_i$ is applied at some step $j \ge i$. Let $\mathrm{chase}(D, \Sigma) = \bigcup_i I_i$ denote the (possibly infinite) result of the sequence.

Then:

1. $\mathrm{chase}(D, \Sigma)$ is a model of $D$ and $\Sigma$: $D \subseteq \mathrm{chase}(D, \Sigma)$ and $\mathrm{chase}(D, \Sigma) \models \Sigma$.
2. For every model $I$ of $D$ and $\Sigma$ (possibly infinite and possibly containing labeled nulls), there exists a homomorphism from $\mathrm{chase}(D, \Sigma)$ to $I$ that is the identity on $\mathbf{C}$.
3. For every conjunctive query $q(\bar x)$ without nulls, $\mathrm{cert}(q, D, \Sigma) = q(\mathrm{chase}(D, \Sigma))$, where $q(I)$ denotes the set of tuples of constants $h(\bar x)$ over all homomorphisms $h$ from the body atoms of $q$ to $I$.

## Depends on

- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)
- [Oblivious and semi-oblivious chase termination](../chase-termination/oblivious-and-semi-oblivious-chase.md)
- [Piece-wise linear sets of TGDs](../piece-wise-linear-sets-of-tgds.md)
- [Answers of a conjunctive query](../../conjunctive-queries-and-join-processing/conjunctive-queries/answers-of-a-conjunctive-query.md)

## Proof depends on

- [Conjunctive queries are preserved under homomorphisms](../../conjunctive-queries-and-join-processing/conjunctive-queries/conjunctive-queries-are-preserved-under-homomorphisms.md)

## Sources

- Gerald Berger, Georg Gottlob, Andreas Pieris and Emanuel Sallinger, "The Space-Efficient Core of Vadalog", *ACM Transactions on Database Systems* 47(1), pp. 1-46, 2022, doi:[10.1145/3488720](https://doi.org/10.1145/3488720); read in the Oxford Research Archive author manuscript (<https://ora.ox.ac.uk/objects/uuid:2568901e-56c9-40f3-bb90-e4964e601411/files/sn009w3415>, 46 pp., March 2022): Section 2, pp. 5-7, Proposition 2.1 (parts 1 and 2), and Appendix A.1, p. 35 (consequence for $\mathrm{cert}(q, D, \Sigma)$).
- Gerald Berger, Georg Gottlob, Andreas Pieris and Emanuel Sallinger, "The Space-Efficient Core of Vadalog", *Proceedings of the 38th ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2019)*, pp. 270-284, 2019, doi:[10.1145/3294052.3319688](https://doi.org/10.1145/3294052.3319688); read in the Oxford Research Archive copy (<https://ora.ox.ac.uk/objects/uuid:4488ed95-c2b4-40cc-9ff2-ac97d10b0c23/files/mfcbb7ec2af4be7620b1a42ff6fdb25f8>, 12 pp.): Section 2, p. 4, Proposition 2.1 ($\mathrm{cert}(q, D, \Sigma) = q(\mathrm{chase}(D, \Sigma))$); and in arXiv:1809.05951v1 (<https://arxiv.org/abs/1809.05951v1>): Section 2, p. 4, Proposition 2.1.
