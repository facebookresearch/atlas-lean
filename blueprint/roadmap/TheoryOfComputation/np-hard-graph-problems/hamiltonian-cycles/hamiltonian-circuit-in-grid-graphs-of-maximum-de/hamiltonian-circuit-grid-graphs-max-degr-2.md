# HAMILTONIAN CIRCUIT IN GRID GRAPHS OF MAXIMUM DEGREE 3 is NP-complete

The decision problem HAMILTONIAN CIRCUIT IN GRID GRAPHS OF MAXIMUM DEGREE 3 belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [HAMILTONIAN CIRCUIT IN GRID GRAPHS OF MAXIMUM DEGREE 3 belongs to NP](hamiltonian-circuit-grid-graphs-max-degr-2-2.md), and [SAT reduces to HAMILTONIAN CIRCUIT IN GRID GRAPHS OF MAXIMUM DEGREE 3](sat-dec-poly-many-one-red-hamiltonian-ci.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [HAMILTONIAN CIRCUIT IN GRID GRAPHS OF MAXIMUM DEGREE 3 as a decision problem](hamiltonian-circuit-grid-graphs-max-degr.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [HAMILTONIAN CIRCUIT IN GRID GRAPHS OF MAXIMUM DEGREE 3 belongs to NP](hamiltonian-circuit-grid-graphs-max-degr-2-2.md)
- [SAT reduces to HAMILTONIAN CIRCUIT IN GRID GRAPHS OF MAXIMUM DEGREE 3](sat-dec-poly-many-one-red-hamiltonian-ci.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-hard-problems-beyond-graphs/k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- C. H. Papadimitriou and U. V. Vazirani, "On two geometric problems related to the travelling salesman problem", Journal of Algorithms 5 (1984), 231-246, doi:10.1016/0196-6774(84)90029-4.
- A. Itai, C. H. Papadimitriou and J. L. Szwarcfiter, "Hamilton paths in grid graphs", SIAM Journal on Computing 11 (1982), 676-686, doi:10.1137/0211056.
- E. M. Arkin, S. P. Fekete, K. Islam, H. Meijer, J. S. B. Mitchell, Y. Núñez-Rodríguez, V. Polishchuk, D. Rappaport and H. Xiao, "Not being (super)thin or solid is hard: A study of grid Hamiltonicity", Computational Geometry 42 (2009), 582-605, doi:10.1016/j.comgeo.2008.11.004.
