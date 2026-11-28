# PLANAR HAMILTONIAN COMPLETION is NP-complete

PLANAR HAMILTONIAN COMPLETION is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it. Source: Johnson (1982); Wigderson (1982).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PLANAR HAMILTONIAN COMPLETION belongs to NP](../part-02/planar-hamiltonian-completion-mem-np.md), and [SAT reduces to PLANAR HAMILTONIAN COMPLETION](../part-02/sat-dec-poly-many-one-red-planar-hamilto.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [PLANAR HAMILTONIAN COMPLETION as a decision problem](planar-hamiltonian-completion-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PLANAR HAMILTONIAN COMPLETION belongs to NP](../part-02/planar-hamiltonian-completion-mem-np.md)
- [SAT reduces to PLANAR HAMILTONIAN COMPLETION](../part-02/sat-dec-poly-many-one-red-planar-hamilto.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)
