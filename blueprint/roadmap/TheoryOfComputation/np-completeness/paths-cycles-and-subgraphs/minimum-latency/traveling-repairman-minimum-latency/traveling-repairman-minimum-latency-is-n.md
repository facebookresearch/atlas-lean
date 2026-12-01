# TRAVELING REPAIRMAN (MINIMUM LATENCY) is NP-complete

The decision problem [TRAVELING REPAIRMAN (MINIMUM LATENCY)](traveling-repairman-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TRAVELING REPAIRMAN (MINIMUM LATENCY) belongs to NP](traveling-repairman-mem-np.md), and [SAT reduces to TRAVELING REPAIRMAN (MINIMUM LATENCY)](sat-dec-poly-many-one-red-traveling-repa.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Traveling Repairman Dec](traveling-repairman-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TRAVELING REPAIRMAN (MINIMUM LATENCY) belongs to NP](traveling-repairman-mem-np.md)
- [SAT reduces to TRAVELING REPAIRMAN (MINIMUM LATENCY)](sat-dec-poly-many-one-red-traveling-repa.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Afrati et al. (1986); Crescenzi and Kann, MINIMUM TRAVELING REPAIRMAN; Blum et al. (1994); Sitters (2002).
