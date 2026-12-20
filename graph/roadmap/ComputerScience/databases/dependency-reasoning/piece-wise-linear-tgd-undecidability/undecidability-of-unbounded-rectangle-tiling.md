# Undecidability of unbounded rectangle tiling

No algorithm decides the problem $\mathsf{UnboundedTiling}$ defined in [Unbounded rectangle tiling systems](unbounded-rectangle-tiling-system.md): given a tiling system $\mathbb{T} = (T, L, R, H, V, a, b)$, decide whether a tiling for $\mathbb{T}$ exists, of some width $n > 0$ and height $m > 0$ that are not part of the input. As in that definition, the start and finish tiles $a$ and $b$ need not be distinct, the left and right column conditions apply even for $n = 1$, and both corner conditions apply even for $m = 1$.

For decidability by multi-stack machines, use the following encoding convention, not specified by the papers. Name tiles by distinct natural numbers. Write a number in binary, most significant digit first, without leading zeros and with $0$ written as one digit. Prefix each digit with a $1$ and append a single $0$ after the last digit. Write $T,L,R,H,V$ in that order as lists, then write $a,b$. Each list starts with its length and contains its entries in strictly increasing lexicographic order, writing the two numbers in a pair consecutively. Prefix the whole string with a $1$ to obtain the binary representation of a natural number. Reject malformed codes, including invalid systems and trailing data.

## Depends on

- [Unbounded rectangle tiling systems](unbounded-rectangle-tiling-system.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Tile rules for a Turing machine computation](machine-row-tiles.md)
- [Successive tile rows trace a Turing machine computation](machine-rows-simulate-steps.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Berger and coauthors cite van Emde Boas for undecidability. The 1996 report encodes machine steps by matching edge colours and uses a square of unknown size with prescribed boundary colours for halting on a blank semi-infinite tape. For a different convention with four border sets and no designated corner tiles, see [The bordered finite-rectangle domino problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-problem-is-undecidable.md).

The following steps remain for a reduction using [Tile rules for a Turing machine computation](machine-row-tiles.md):

1. Reduce halting of a partial recursive code on its input to reaching an accepting state on a blank semi-infinite tape under the simulation's start-state and left-end restrictions.
2. Construct a total computable map to the encoded systems above, enforcing initial and accepting rows with just the two left corners, the two disjoint border sets and the adjacency relations, taking account of the direction of time.
3. Prove both that every accepting run fits some finite rectangle and that every permitted rectangle yields an accepting run, including the boundary cases of one row or one column.

## Sources

- G. Berger, G. Gottlob, A. Pieris and E. Sallinger, *The Space-Efficient Core of Vadalog*, [ACM Transactions on Database Systems 47(1) (2022)](https://doi.org/10.1145/3488720) (not read; unverified). [Oxford Research Archive accepted manuscript](https://ora.ox.ac.uk/objects/uuid:2568901e-56c9-40f3-bb90-e4964e601411/files/sn009w3415), §5, p. 22, after Theorem 5.1: the problem, both adjacency directions and the undecidability attribution to reference 13.
- G. Berger, G. Gottlob, A. Pieris and E. Sallinger, *The Space-Efficient Core of Vadalog*, [PODS 2019, pp. 270-284](https://doi.org/10.1145/3294052.3319688) (not read; unverified). [Oxford Research Archive accepted manuscript](https://ora.ox.ac.uk/objects/uuid:4488ed95-c2b4-40cc-9ff2-ac97d10b0c23/files/mfcbb7ec2af4be7620b1a42ff6fdb25f8), §5, p. 10, and [arXiv:1809.05951v1](https://arxiv.org/pdf/1809.05951v1), §5, pp. 9-10: the problem and the attribution to reference 8.
- P. van Emde Boas, *The Convenience of Tilings*, in A. Sorbi (ed.), [Complexity, Logic, and Recursion Theory](https://doi.org/10.1201/9780429187490-12), Marcel Dekker (1997), pp. 331-363 (not read; unverified). [ILLC Technical Report CT-1996-01](https://eprints.illc.uva.nl/id/eprint/1070/), University of Amsterdam (1996), §3, pp. 7-10, on colours, compatibility relations and machine diagrams, and §5, p. 23, on the blank-tape reduction to squares. This is background for the expansion, not a proof for the boundary conditions above.
- D. Gottesman and S. Irani, [The Quantum and Classical Complexity of Translationally-Invariant Tiling and Hamiltonian Problems](https://theoryofcomputing.org/articles/v009a002/v009a002.pdf), *Theory of Computing* 9(2) (2013), §3, Table 3 and pp. 44-46, for the row simulation only.
