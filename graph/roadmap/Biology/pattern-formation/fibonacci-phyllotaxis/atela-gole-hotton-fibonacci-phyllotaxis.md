# Atela–Golé–Hotton dynamical model of Fibonacci phyllotaxis

This node covers the dynamical-systems account of botanical spiral phyllotaxis: the experimental and numerical observations of S. Douady and Y. Couder (1996), who found that sequential inhibitory placement of primordia reproduces the Fibonacci spiral modes seen in plants, and the rigorous bifurcation and lattice-transition theorem of P. Atela, C. Golé, and S. Hotton (2002) for a discrete dynamical system built on the Douady–Couder model. Model the growing cylindrical shoot apex as $\mathbb{S}^1 \times [0, \infty)$ where primordia appear sequentially at the rim $z = 0$ and drift vertically at constant plastochrone rise $G > 0$ (or equivalently along a spiral lattice with divergence angle $d \in [0, 1)$). Under Hofmeister's rule, each new primordium forms at the angular location on the rim maximizing the Euclidean distance from existing primordia (equivalently minimizing a repulsive inhibitory potential). Atela, Golé, and Hotton proved that as the dimensionless rise $G$ decreases continuously, the stable spiral equilibria undergo a canonical sequence of symmetric period-preserving transitions in which the visible opposed parastichy pair $(m, n)$ shifts according to Farey/Stern–Brocot addition $(m, n) \mapsto (n, m+n)$, locking into consecutive Fibonacci numbers $(F_k, F_{k+1})$ with divergence angle converging to the golden angle $2\pi / \phi^2$ ($\phi = (1 + \sqrt{5})/2$).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Cylindrical lattice geometry of spiral phyllotaxis: divergence angle $d$, rise $G$, visible opposed parastichy pairs $(m, n)$, and van Iterson's rhombic-lattice diagram.
2. Formulation of the Hofmeister max-min distance discrete dynamical system on the space of primordia configurations.
3. Proof of the Atela–Golé–Hotton bifurcation theorem: fixed points correspond to rhombic/hexagonal lattices, stability regions partition parameter space along the van Iterson tree, and decreasing $G$ induces Fibonacci parastichy transitions converging to the golden angle.

## Sources

- P. Atela, C. Golé, and S. Hotton, "A dynamical system for plant pattern formation: a rigorous analysis", *Journal of Nonlinear Science* 12 (2002), 641–676.
- S. Douady and Y. Couder, "Phyllotaxis as a dynamical self organizing process I–III", *Journal of Theoretical Biology* 178 (1996), 255–312.
