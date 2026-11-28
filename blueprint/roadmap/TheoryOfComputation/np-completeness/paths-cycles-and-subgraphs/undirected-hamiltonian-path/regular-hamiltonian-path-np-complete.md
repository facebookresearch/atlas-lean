# HAMILTONIAN PATH on k-regular graphs is NP-complete for every fixed `k ≥ 3`

HAMILTONIAN PATH on k-regular graphs is NP-complete for every fixed `k ≥ 3`: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution (for each admissible value of the fixed parameter) lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN PATH on k-regular graphs belongs to NP for every fixed `k ≥ 3`](regular-hamiltonian-path-mem-np.md), and [SAT reduces to HAMILTONIAN PATH on k-regular graphs for every fixed `k ≥ 3`](sat-dec-poly-many-one-red-regular-hamilt.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HAMILTONIAN PATH on k-regular graphs (fixed k) as a decision problem](regular-hamiltonian-path-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN PATH on k-regular graphs belongs to NP for every fixed `k ≥ 3`](regular-hamiltonian-path-mem-np.md)
- [SAT reduces to HAMILTONIAN PATH on k-regular graphs for every fixed `k ≥ 3`](sat-dec-poly-many-one-red-regular-hamilt.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [GT39]; Picouleau (1994).
