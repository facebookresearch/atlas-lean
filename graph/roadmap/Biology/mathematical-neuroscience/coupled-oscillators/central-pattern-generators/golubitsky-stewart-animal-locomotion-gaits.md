# Golubitsky–Stewart–Buono–Collins symmetry classification of animal locomotion gaits

This node covers the symmetry analysis of locomotor central pattern generators (CPGs) by M. Golubitsky, I. Stewart, P.-L. Buono, and J. J. Collins (1998, 1999) and the classification of primary quadruped gaits by P.-L. Buono and M. Golubitsky (2001). A CPG is modelled as a network of identical cells (identical systems of ordinary differential equations) with identical coupling, and a gait as a periodic solution of the network; a *primary* gait is one in which every cell emits the same waveform up to exact phase shifts between cells. The symmetry of a periodic solution of a $\Gamma$-equivariant system is a pair $K \subseteq H$ of subgroups of $\Gamma$, the spatial symmetries $K$ (which fix the solution pointwise) and the spatio-temporal symmetries $H$ (which fix it up to a time shift), and the $H/K$ theorem characterizes the pairs that occur. Golubitsky, Stewart, Buono, and Collins showed that:

1. the standard quadruped gaits walk, trot and pace cannot all be realized by a single four-cell network (one cell per leg) without introducing unwanted conjugacies between trot and pace, which would make these two gaits dynamically equivalent;
2. a single eight-cell network, two cells per leg, with symmetry group $\Gamma = \mathbb{Z}_4 \times \mathbb{Z}_2$, models all primary quadruped gaits without these conjugacies, and the same modular design extends to hexapods, centipedes and millipedes.

Buono and Golubitsky (2001) proved that this eight-cell network is the smallest network, under the modelling assumptions, that produces walk, trot and pace as nonconjugate periodic solutions (their Theorem 3.2, which rests on their general theorem classifying spatio-temporal symmetries of periodic solutions of equivariant systems); that its primary gaits are walk, trot, pace, bound, jump and pronk; and that, under mild assumptions on the cells and the coupling, all of these except pronk arise by Hopf bifurcation from a stand equilibrium when only coupling strengths are varied (their Theorem 4.1). The transverse and rotary gallops are not primary gaits of this network and lie outside this classification.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Definition of the spatial and spatio-temporal symmetry pair $(H, K)$ of a periodic solution of a $\Gamma$-equivariant ODE, and the $H/K$ theorem characterizing the pairs that occur (Buono and Golubitsky, 2001).
2. The four-cell obstruction: no single four-cell network realizes walk, trot and pace without a conjugacy between trot and pace (Golubitsky, Stewart, Buono, and Collins, 1998).
3. Minimality of the eight-cell $\mathbb{Z}_4 \times \mathbb{Z}_2$ network for walk, trot and pace (Theorem 3.2), and the existence of its primary gaits other than pronk by Hopf bifurcation as coupling strengths vary (Theorem 4.1 of Buono and Golubitsky, 2001).

## Sources

- M. Golubitsky, I. Stewart, P.-L. Buono, and J. J. Collins, "Symmetry in locomotor central pattern generators and animal gaits", *Nature* 401 (1999), 693–695.
- M. Golubitsky, I. Stewart, P.-L. Buono, and J. J. Collins, "A modular network for legged locomotion", *Physica D* 115 (1998), 56–72.
- P.-L. Buono and M. Golubitsky, "Models of central pattern generators for quadruped locomotion. I. Primary gaits", *Journal of Mathematical Biology* 42 (2001), 291–326.
