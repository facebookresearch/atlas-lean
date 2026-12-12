# Zipper network model of extracellular-matrix failure

A planar hexagonal network of $286$ linear springs joined at pin joints represents elastin-rich extracellular matrix:
springs of one type (elastin) form long fibres that do not percolate across the network, each reaching about three
quarters of the way across and overlapping fibres from the opposite side in a zipper-like arrangement, and springs of a
second type (proteoglycans) form the rest of the lattice. The network also has torsional springs at the joints. Its
elastic energy is

$$E = \frac12 \sum \bigl(k\, \Delta l^2 + b\, \Delta\theta^2\bigr),$$

where the sum runs over all linear and bond-bending springs, $\Delta l$ is the change in length of a spring from its
stress-free length, $k > 0$ its spring constant, $\Delta\theta$ the change of the angle between two adjacent springs from
its stress-free value and $b > 0$ the bond-bending constant. In a uniaxial failure test the left boundary is fixed, the
right boundary is displaced in steps, and the top and bottom boundary nodes and the internal nodes are free; at each step
the configuration is the one obtained by the source's numerical minimization of $E$ (simulated annealing; not
necessarily a global minimizer), every spring whose strain exceeds its failure threshold is removed, the
network being re-equilibrated after removals before the next step (so that breaks can cascade). Stress is the derivative
of $E$ with respect to the imposed strain.

## Remarks

Background from the source, not part of the definition.

In the source the two spring types have $k = 6$ and $k = 2$ and failure strains
$200\%$ and $0.5\%$, $b = 0.1$, with spring constants first drawn in $1 \pm 0.9$ to make the initial cell sizes
heterogeneous, and enzymatic digestion is represented by weakening or removing springs of one type.

## Depends on

## Proof depends on

## Sources

- M. C. Ritter, R. Jesudason, A. Majumdar, D. Stamenović, J. A. Buczek-Thomas, P. J. Stone, M. A. Nugent and B. Suki, "A zipper network model of the failure mechanics of extracellular matrices", *Proceedings of the National Academy of Sciences* 106(4) (2009), 1081–1086, <https://doi.org/10.1073/pnas.0808414106>; published version (open access; PubMed Central <https://pmc.ncbi.nlm.nih.gov/articles/PMC2633546/>), Methods, "Network Model" (hexagonal lattice of 286 linear springs with pin joints and torsional springs, the energy $E$, boundary conditions of the stretching test, energy minimization, stress by differentiating $E$), "ZNM" (spring constants, failure thresholds, $b$, zipper topology shown in Fig. 1, randomized initial geometry) and "Testing the ZNM" (strain steps, removal of springs beyond threshold, avalanching kept). The source minimizes $E$ numerically by simulated annealing and differentiates numerically; the failure strains, stress curves and digestion results are numerical and are not stated here.
