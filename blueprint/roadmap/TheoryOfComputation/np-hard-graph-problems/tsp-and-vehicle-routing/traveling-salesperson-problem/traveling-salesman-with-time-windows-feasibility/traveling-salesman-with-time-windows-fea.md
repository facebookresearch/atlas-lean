# TRAVELING SALESMAN WITH TIME WINDOWS: FEASIBILITY is NP-complete

The decision problem [TRAVELING SALESMAN WITH TIME WINDOWS: FEASIBILITY](tsp-time-windows-feasibility-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TRAVELING SALESMAN WITH TIME WINDOWS: FEASIBILITY belongs to NP](tsp-time-windows-feasibility-mem-np.md), and [SAT reduces to TRAVELING SALESMAN WITH TIME WINDOWS: FEASIBILITY](sat-dec-poly-many-one-red-tsp-time-windo.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Tsp Time Windows Feasibility Dec](tsp-time-windows-feasibility-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TRAVELING SALESMAN WITH TIME WINDOWS: FEASIBILITY belongs to NP](tsp-time-windows-feasibility-mem-np.md)
- [SAT reduces to TRAVELING SALESMAN WITH TIME WINDOWS: FEASIBILITY](sat-dec-poly-many-one-red-tsp-time-windo.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- M. W. P. Savelsbergh, "Local search in routing problems with time windows", Annals of Operations Research 4 (1985), 285-305, doi:10.1007/BF02022044.
- M. W. P. Savelsbergh, *Computer Aided Routing*, CWI Tract 75, Centrum voor Wiskunde en Informatica, Amsterdam (1992), Section 4.1, pp. 19-20 (the statement and proof: "The problem of determining whether there exists a feasible tour for the TSPTW is NP-complete in the strong sense").
