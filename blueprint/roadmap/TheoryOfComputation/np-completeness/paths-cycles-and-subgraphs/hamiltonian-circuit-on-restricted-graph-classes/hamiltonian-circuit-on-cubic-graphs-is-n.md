# HAMILTONIAN CIRCUIT ON CUBIC GRAPHS is NP-complete

Deciding whether a finite simple undirected graph in which every vertex has degree three has a Hamiltonian circuit is NP-complete.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN CIRCUIT ON CUBIC GRAPHS belongs to NP](hamiltonian-circuit-cubic-mem-np.md), and [SAT reduces to HAMILTONIAN CIRCUIT ON CUBIC GRAPHS](sat-dec-poly-many-one-red-hamiltonian-ci-14.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN CIRCUIT ON CUBIC GRAPHS belongs to NP](hamiltonian-circuit-cubic-mem-np.md)
- [SAT reduces to HAMILTONIAN CIRCUIT ON CUBIC GRAPHS](sat-dec-poly-many-one-red-hamiltonian-ci-14.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
