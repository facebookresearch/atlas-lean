# ORIENTEERING is NP-complete

ORIENTEERING is NP-complete: the decision problem over bitstrings that accepts exactly the bitstrings that decode to a well-formed instance with a solution lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [ORIENTEERING belongs to NP](orienteering-mem-np.md), and [SAT reduces to ORIENTEERING](sat-dec-poly-many-one-red-orienteering.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [ORIENTEERING as a decision problem](orienteering-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [ORIENTEERING belongs to NP](orienteering-mem-np.md)
- [SAT reduces to ORIENTEERING](sat-dec-poly-many-one-red-orienteering.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Golden, Levy and Vohra (1987) (problem, NP-hardness); Garey and Johnson (1979), [GT39].
