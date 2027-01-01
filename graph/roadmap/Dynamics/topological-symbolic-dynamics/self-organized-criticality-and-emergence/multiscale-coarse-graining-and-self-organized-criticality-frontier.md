# Scaling limits of Abelian sandpiles on the integer lattice

Rescaled odometers of single-source Abelian sandpiles on $\mathbb{Z}^d$ converge to the solution of an obstacle problem, and the stationary driven sandpile has mean-field avalanche exponents in dimensions $d \ge 5$.

## Statement

On the integer lattice $\mathbb{Z}^d$ ($d \ge 2$), rescaled odometers of the $n$-chip single-source Abelian sandpile on a constant background $h \le 2d - 2$ converge, locally uniformly away from the source, to the viscosity solution of an obstacle problem with an integer-superharmonic Hessian constraint (Pegden and Smart), whose $d = 2$ pattern exhibits an Apollonian circle-packing structure (Levine, Pegden, and Smart), whereas the divisible-sandpile and rotor-router analogs converge to a Euclidean ball (Levine and Peres). The limit of the sandpile odometers is singular at the source, while each rescaled odometer is finite there, so their convergence is uniform across the source only after the discrete fundamental solution is subtracted. For the stationary driven Bak–Tang–Wiesenfeld sandpile on $\mathbb{Z}^d$ with $d \ge 5$, the avalanche exponents take their mean-field values (Bhupatiraju, Hanson, and Járai; Hutchcroft).

## Expansion

- **Sandpile PDE scaling limit:** The linked discrete obstacle formula treats the point source on zero background, assuming a finite legal stabilizing sequence. Prove finite legal stabilization for that point source and account for the other constant backgrounds $h\le 2d-2$. Develop the compactness and uniqueness steps for Pegden–Smart convergence, distinguishing local uniform convergence of the odometer away from the source from convergence after subtraction of the lattice fundamental solution. State the continuum viscosity obstacle problem and its integer-superharmonic Hessian constraint. In dimension two, state the Apollonian characterization of the admissible Hessians and the conditional local triangulation result separately, including the hypotheses on the three quadratic patches. Develop the Levine–Peres spherical bounds yielding the ball limits for the divisible sandpile and rotor-router aggregation.
- **High-dimensional avalanche exponents ($d\ge 5$):** Use the finite-volume stationary measure and the Majumdar–Dhar burning bijection to develop the infinite-volume connection between sandpile waves and wired uniform spanning forests. State the comparisons with forest pasts and with the forest formed by wiring the addition site to infinity. Give the Bhupatiraju–Hanson–Járai radius and size bounds and the sharp Hutchcroft mean-field tails, distinguishing avalanche radius, the number of distinct sites toppled, and the total number of topplings.

## Depends on

- [Dhar's burning algorithm for recurrent sandpiles](dhar-burning-algorithm.md)
- [Majumdar–Dhar burning bijection with spanning trees](majumdar-dhar-burning-bijection.md)

## Proof depends on


- [Majumdar–Dhar burning bijection with spanning trees](majumdar-dhar-burning-bijection.md)
- [Avalanche Green-function identity for the stationary Abelian sandpile](sandpile-avalanche-green-function-identity.md)
- [Discrete obstacle formula for the point-source sandpile odometer](../full-shift-and-cellular-automata/point-source-sandpile-discrete-obstacle.md)
- [Uniform stationary measure of the driven sandpile](sandpile-uniform-stationary-measure.md)

## Sources

- P. Bak, C. Tang, and K. Wiesenfeld, ["Self-organized criticality: An explanation of the $1/f$ noise"](https://doi.org/10.1103/PhysRevLett.59.381), *Physical Review Letters* 59 (1987), no. 4, 381–384.
- L. Levine and Y. Peres, ["Strong spherical asymptotics for rotor-router aggregation and the divisible sandpile"](https://doi.org/10.1007/s11118-008-9104-6), *Potential Analysis* 30 (2009), 1–27.
- W. Pegden and C. K. Smart, ["Convergence of the Abelian sandpile"](https://doi.org/10.1215/00127094-2079677), *Duke Mathematical Journal* 162 (2013), no. 4, 627–642.
- L. Levine, W. Pegden, and C. K. Smart, ["Apollonian structure in the Abelian sandpile"](https://doi.org/10.1007/s00039-016-0358-7), *Geometric and Functional Analysis* 26 (2016), no. 1, 306–336; and ["The Apollonian structure of integer superharmonic matrices"](https://doi.org/10.4007/annals.2017.186.1.1), *Annals of Mathematics* 186 (2017), no. 1, 1–67.
- S. Bhupatiraju, J. Hanson, and A. A. Járai, ["Inequalities for critical exponents in $d$-dimensional sandpiles"](https://doi.org/10.1214/17-EJP111), *Electronic Journal of Probability* 22 (2017), paper no. 85, 1–51.
- T. Hutchcroft, ["Universality of high-dimensional spanning forests and sandpiles"](https://doi.org/10.1007/s00440-019-00923-3), *Probability Theory and Related Fields* 176 (2020), no. 1–2, 533–597.
