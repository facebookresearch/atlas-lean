# RNA structure prediction with arbitrary pseudoknots is NP-complete for input nearest-neighbour energies

In the nearest neighbour pseudoknot model of Lyngsø and Pedersen (2000), a secondary structure on a sequence $s \in \{A, C, G, U\}^n$ is a set $S$ of base pairs $i \cdot j$ with $1 \le i < j \le n$ in which each base is in at most one pair, with no restriction against crossing pairs, and its energy is

$$E(S) = \sum_{i \cdot j \in S} E(i \cdot j, i + 1, j - 1),$$

where the energy of a pair depends only on the types of the two paired bases, the types of the neighbouring bases $i + 1$ and $j - 1$, and, if a neighbour is itself paired, on its partner.

The decision problem has as input a sequence $s$, a base-pair energy function $E$ of this form (a finite table of values, part of the input), and a threshold value $E_0$, and asks whether some secondary structure $S$ on $s$ has $E(S) < E_0$. Lyngsø and Pedersen prove that this problem is NP-complete. Membership in NP is immediate, since $E(S)$ is computed in polynomial time, and hardness is proved by a reduction from 3-SAT that builds both the sequence and the energy function from the formula, so the sequence and the energy table are both input.

The result is a worst-case statement about this problem. It does not say that every fixed energy function makes pseudoknotted prediction hard: allowing crossing pairs alone does not cause hardness, and for the identically zero energy every structure is optimal, so the problem is trivial. What follows from NP-completeness is that a worst-case polynomial algorithm handling all energy functions of this model would imply P = NP. By contrast, secondary structure prediction without pseudoknots is solvable in polynomial time, as the paper recalls.

## Depends on

- [Arcs $(i,j)$ with $1 \le i < j \le n$](../../rna-and-protein-structure-combinatorics/arcs.md)
- [Linear chord diagrams: sets of pairs with disjoint endpoints and no restriction on crossings](../../chord-diagram-models-of-rna-pseudoknots/linear-chord-diagram.md)
- [Decision problems on bit strings](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md)
- [NP-completeness under polynomial-time many-one reductions](../../../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [The certificate definition of NP](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [NP-hardness of 3-SAT with at most three literals per clause](../../../../../TheoryOfComputation/np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/sat3-dec-np-hard.md)
- [Transfer of NP-hardness along polynomial-time many-one reductions](../../../../../TheoryOfComputation/np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)
- [NP-completeness from NP membership and NP-hardness](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/canonical-machine-complexity/mk.md)
- [Equality of P and NP if an NP-complete problem lies in P](../../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/consequences-of-canonical-polynomial-time-reduct/p-eq-np.md)

## Expansion

1. Membership in NP of the strict threshold problem for an explicit bit encoding of the sequence, nearest-neighbour energy table and threshold.
2. Correctness and polynomial running time of the 3-SAT reduction with variable and clause blocks: some structure has energy below $E_0$ exactly when the formula is satisfiable.
3. NP-hardness for larger energy models that admit a polynomial-time, answer-preserving translation of nearest-neighbour instances.

## Sources

- R. B. Lyngsø and C. N. S. Pedersen, RNA pseudoknot prediction in energy-based models, J. Comput. Biol. 7 (2000), 409–427. <https://doi.org/10.1089/106652700750050862>
- R. B. Lyngsø and C. N. S. Pedersen, Pseudoknots in RNA secondary structures, in Proceedings of the Fourth Annual International Conference on Computational Molecular Biology (RECOMB 2000), ACM, 2000, 201–209. <https://doi.org/10.1145/332306.332551>
