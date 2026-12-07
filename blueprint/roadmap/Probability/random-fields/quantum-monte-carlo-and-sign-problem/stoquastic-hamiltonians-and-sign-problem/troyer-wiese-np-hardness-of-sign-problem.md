# Troyer–Wiese NP-hardness of curing the generic QMC sign problem

Any general polynomial-time mapping that eliminates the QMC sign problem for arbitrary local quantum spin Hamiltonians with polynomial mixing and sampling cost would solve the NP-hard three-dimensional $\pm J$ Ising spin-glass ground-state problem in randomized polynomial time.

Consider the family of $2$-local quantum spin-$1/2$ Hamiltonians on arbitrary graphs $G = (V, E)$ with couplings $J_{ij} \in \{0, -1, +1\}$ (including the non-planar three-dimensional $\pm J$ Ising spin glass $H_{\mathrm{SG}} = -\sum_{(i,j)\in E} J_{ij} Z_i Z_j$ and its rotated $XX$ representation $H_{\mathrm{SG}}^X = -\sum_{(i,j)\in E} J_{ij} X_i X_j$).

1. (Barahona NP-hardness) Deciding whether the ground-state energy $E_0(H_{\mathrm{SG}})$ of a three-dimensional (or two-layer planar) $\pm J$ Ising spin glass lies below a threshold $E_*$ is NP-complete.
2. (Troyer–Wiese sign-problem obstruction) Suppose there existed a polynomial-time algorithm mapping every local Hamiltonian $H$ in this class to a sign-free classical Monte Carlo ensemble (positive configuration weights computable in polynomial time) whose Markov chain mixes and estimates $\langle H \rangle_\beta$ to additive accuracy strictly below $1/4$ at inverse temperature $\beta = N \log 2 + \log 4$ in time polynomial in $N$ and $\beta$ (so total error $|\widehat{E} - E_0| < 1/2$ uniquely identifies the integer ground energy $E_0$). Then $\mathrm{NP} \subseteq \mathrm{BPP}$ (equivalently, a generic polynomial-time solution to the sign problem is NP-hard).

## Depends on

- [Exponential variance and sample-complexity blow-up from the sign problem](sign-problem-exponential-variance-blow-up.md)
- [GROUND STATE OF A PLANAR SPIN GLASS IN A MAGNETIC FIELD is NP-complete](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/maximum-cut-on-restricted-graph-classes/planar-spin-glass-field-np-complete.md)
- [MAXIMUM CUT is NP-complete](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/maximum-cut/max-cut-np-complete.md)

## Proof depends on

- [Exponential variance and sample-complexity blow-up from the sign problem](sign-problem-exponential-variance-blow-up.md)
- [GROUND STATE OF A PLANAR SPIN GLASS IN A MAGNETIC FIELD is NP-complete](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/maximum-cut-on-restricted-graph-classes/planar-spin-glass-field-np-complete.md)
- [MAXIMUM CUT is NP-complete](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/maximum-cut/max-cut-np-complete.md)

## Expansion

Decompose into: (a) formal reduction from MaxCut / planar spin glass in a magnetic field to the 3D $\pm J$ Ising spin-glass ground-state decision problem (Barahona 1982); (b) finite-temperature separation showing that at $\beta = (N \log 2 + \log 4)$ on integer energies, $\langle H \rangle_\beta - E_0 < 1/4$ isolates the exact integer ground energy $E_0$; (c) embedding of classical $\pm J$ Ising instances into non-stoquastic $X_i X_j$ spin Hamiltonians; and (d) the $\mathrm{NP} \subseteq \mathrm{BPP}$ conclusion from a polynomial-time sign-free QMC sampler.

## Sources

- M. Troyer and U.-J. Wiese, *Computational complexity and fundamental limitations to fermionic quantum Monte Carlo simulations*, Physical Review Letters 94(17) (2005), 170201, [DOI:10.1103/PhysRevLett.94.170201](https://doi.org/10.1103/PhysRevLett.94.170201).
- F. Barahona, *On the computational complexity of Ising spin glass models*, Journal of Physics A: Mathematical and General 15(10) (1982), 3241–3253, [DOI:10.1088/0305-4470/15/10/028](https://doi.org/10.1088/0305-4470/15/10/028).
