# K-FACILITY LOCATION is NP-complete

The decision problem [K-FACILITY LOCATION](k-facility-location-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [K-FACILITY LOCATION belongs to NP](k-facility-location-mem-np.md), and [SAT reduces to K-FACILITY LOCATION](sat-dec-poly-many-one-red-k-facility-loc.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [K Facility Location Dec](k-facility-location-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [K-FACILITY LOCATION belongs to NP](k-facility-location-mem-np.md)
- [SAT reduces to K-FACILITY LOCATION](sat-dec-poly-many-one-red-k-facility-loc.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Crescenzi and Kann, MAXIMUM K-FACILITY LOCATION; Cornuéjols, Fisher, and Nemhauser (1977).
