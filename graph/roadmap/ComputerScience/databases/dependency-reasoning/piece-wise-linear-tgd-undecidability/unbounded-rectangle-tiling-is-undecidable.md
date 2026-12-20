# The unbounded rectangle tiling problem is undecidable

No algorithm decides the [unbounded rectangle tiling problem](unbounded-rectangle-tiling-system.md) $\mathsf{UnboundedTiling}$: given a tiling system $\mathbb{T} = (T, L, R, H, V, a, b)$ with $T$ finite, $L, R \subseteq T$ disjoint, $H, V \subseteq T \times T$, and $a, b \in T$, no decision procedure determines whether there exist positive integers $n, m > 0$ and a tiling $f : [n] \times [m] \to T$ for $\mathbb{T}$.

## Depends on

- [Unbounded rectangle tiling systems](unbounded-rectangle-tiling-system.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Berger, Gottlob, Pieris and Sallinger state the undecidability of $\mathsf{UnboundedTiling}$ citing van Emde Boas (1997) (not read; unverified). In ILLC Technical Report CT-1996-01, Section 3 (pp. 7-10) gives the conversion between edge-colored Wang tiles and arbitrary horizontal and vertical compatibility relations $H, V \subseteq T \times T$ and encodes Turing machine space-time diagrams into tile sets $T_M$, and Section 5 (p. 23) reduces the halting problem on a blank semi-infinite tape to the existence of a tiled finite square of unknown size with prescribed boundary colors. A further expansion should link pages for that Turing-machine space-time diagram tile encoding and for the reduction into the left- and right-border, start-tile and finish-tile formulation $(T, L, R, H, V, a, b)$. The [bordered finite-rectangle domino problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-problem-is-undecidable.md) is a related four-border formulation without distinguished start and finish tiles.

## Sources

- Gerald Berger, Georg Gottlob, Andreas Pieris and Emanuel Sallinger, "The Space-Efficient Core of Vadalog", *ACM Transactions on Database Systems* 47(1), pp. 1-46, 2022, doi:[10.1145/3488720](https://doi.org/10.1145/3488720); read in the Oxford Research Archive author manuscript (<https://ora.ox.ac.uk/objects/uuid:2568901e-56c9-40f3-bb90-e4964e601411/files/sn009w3415>, 46 pp., March 2022): Section 5, p. 22 (undecidability of $\mathsf{UnboundedTiling}$, citing van Emde Boas 1997 (not read; unverified)).
- Gerald Berger, Georg Gottlob, Andreas Pieris and Emanuel Sallinger, "The Space-Efficient Core of Vadalog", *Proceedings of the 38th ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2019)*, pp. 270-284, 2019, doi:[10.1145/3294052.3319688](https://doi.org/10.1145/3294052.3319688); read in the Oxford Research Archive copy (<https://ora.ox.ac.uk/objects/uuid:4488ed95-c2b4-40cc-9ff2-ac97d10b0c23/files/mfcbb7ec2af4be7620b1a42ff6fdb25f8>, 12 pp.): Section 5, p. 10; and in arXiv:1809.05951v1 (<https://arxiv.org/abs/1809.05951v1>): Section 5, pp. 9-10.
- Peter van Emde Boas, "The Convenience of Tilings", in A. Sorbi (ed.), *Complexity, Logic, and Recursion Theory*, Lecture Notes in Pure and Applied Mathematics 187, Marcel Dekker, 1997, pp. 331-363, doi:[10.1201/9780429187490-12](https://doi.org/10.1201/9780429187490-12) (not read; unverified); consulted in ILLC Technical Report CT-1996-01, University of Amsterdam, 15 July 1996 (<https://eprints.illc.uva.nl/id/eprint/1070/>): Section 3, pp. 7-10, and Section 5, p. 23.
