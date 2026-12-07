# HAMILTONIAN CYCLE (UNDIRECTED) is NP-complete

The decision problem HAMILTONIAN CYCLE
(UNDIRECTED) belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN CYCLE (UNDIRECTED) belongs to NP](hamiltonian-cycle-undirected-mem-np.md), and [SAT reduces to HAMILTONIAN CYCLE (UNDIRECTED)](sat-dec-poly-many-one-red-hamiltonian-cy.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HAMILTONIAN CYCLE (UNDIRECTED) as a decision problem](hamiltonian-cycle-undirected-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN CYCLE (UNDIRECTED) belongs to NP](hamiltonian-cycle-undirected-mem-np.md)
- [SAT reduces to HAMILTONIAN CYCLE (UNDIRECTED)](sat-dec-poly-many-one-red-hamiltonian-cy.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Michael R. Garey and David S. Johnson, *Computers and Intractability* (1979), HAMILTONIAN CIRCUIT; Richard M. Karp, "Reducibility among combinatorial problems" (1972).
