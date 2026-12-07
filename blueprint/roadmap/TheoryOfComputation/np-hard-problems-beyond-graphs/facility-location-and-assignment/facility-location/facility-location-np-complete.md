# FACILITY LOCATION is NP-complete

FACILITY LOCATION belongs to NP, and every decision
problem $L$ in NP reduces to FACILITY LOCATION by a polynomial-time many-one reduction: there is
a polynomial-time computable map $f$ on bitstrings such that, for every bitstring $x$, $L$
accepts $x$ exactly when FACILITY LOCATION accepts $f(x)$.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [FACILITY LOCATION belongs to NP](facility-location-mem-np.md), and [SAT reduces to FACILITY LOCATION](sat-dec-poly-many-one-red-facility-locat.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The FACILITY LOCATION decision problem](facility-location-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [FACILITY LOCATION belongs to NP](facility-location-mem-np.md)
- [SAT reduces to FACILITY LOCATION](sat-dec-poly-many-one-red-facility-locat.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Gérard Cornuéjols, George L. Nemhauser, and Laurence A. Wolsey, "The uncapacitated facility location problem", in Pitu B. Mirchandani and Richard L. Francis, eds., Discrete Location Theory, Wiley, 1990, 119-171.
