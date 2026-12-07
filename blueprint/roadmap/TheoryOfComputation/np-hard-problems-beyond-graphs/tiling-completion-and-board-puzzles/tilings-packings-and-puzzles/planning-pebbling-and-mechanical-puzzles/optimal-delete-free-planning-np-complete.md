# OPTIMAL DELETE-FREE PLANNING is NP-complete

An instance is a propositional STRIPS task without delete lists, given by actions $o = (\mathrm{pre}(o), \mathrm{add}(o))$, an initial state $I$ and goals $G$ (finite sets of atoms), together with a bound $K \in \mathbb N$. Applying $o$ to a state $S$ gives $S \cup \mathrm{add}(o)$ when $\mathrm{pre}(o) \subseteq S$ and is undefined otherwise. The question is whether some sequence of at most $K$ actions, applied from left to right to $I$, reaches a state containing $G$. Instances are encoded as bitstrings, and bitstrings that do not decode are no-instances. The statement is that this problem is in NP and every NP problem reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [OPTIMAL DELETE-FREE PLANNING belongs to NP](optimal-delete-free-planning-mem-np.md), and [SAT reduces to OPTIMAL DELETE-FREE PLANNING](sat-dec-poly-many-one-red-optimal-delete.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [OPTIMAL DELETE-FREE PLANNING as a decision problem](optimal-delete-free-planning-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [OPTIMAL DELETE-FREE PLANNING belongs to NP](optimal-delete-free-planning-mem-np.md)
- [SAT reduces to OPTIMAL DELETE-FREE PLANNING](sat-dec-poly-many-one-red-optimal-delete.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- T. Bylander, The computational complexity of propositional STRIPS planning, Artificial Intelligence 69 (1994), 165–204.
- J. Hoffmann and B. Nebel, The FF planning system: fast plan generation through heuristic search, Journal of Artificial Intelligence Research 14 (2001), 253–302.
