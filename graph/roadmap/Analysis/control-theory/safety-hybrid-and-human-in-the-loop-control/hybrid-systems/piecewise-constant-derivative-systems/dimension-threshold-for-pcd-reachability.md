# Reachability for piecewise-constant derivative systems is undecidable from dimension three

For deterministic dynamical systems on Euclidean space whose velocity is constant on each region of a finite polyhedral partition, the reachability problem is undecidable as soon as there are three variables, while it is decidable in the plane.

**Theorem (Asarin, Maler and Pnueli).** The reachability problem for PCD systems with three or more variables is undecidable. For two-dimensional PCD systems it is decidable.

Here the question is point reachability for rational data. The planar construction uses full-dimensional open regions with boundary assignments. In its nondegenerate setting each shared edge is an exit on one side and an entry on the other and belongs to the entering region. The convention for a target at a limiting point of infinitely many crossings must be fixed separately.

## Depends on

- [Rational point reachability for PCD systems](rational-point-reachability-for-pcd-systems.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Three-dimensional simulation of normal two-stack machines](three-dimensional-simulation-of-normal-two-stack-machines.md): the three-dimensional reduction.
- [Halting is undecidable](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md): the reduction still has to connect this coding of halting to the normal two-stack model.
- The planar successor algorithm and its test for an indefinitely repeating cycle (Theorem 6).

## Expansion

Give an effective translation of halting into reachability between encoded normal configurations, including a fixed target for a halting run. Verify the rational encoding and the treatment of points outside the simulation regions. Make explicit the passage from three variables to higher dimensions.

For the plane, specify the vertex assignments, check which boundary and nondegeneracy hypotheses the successor algorithm uses, and handle a target equal to a limiting point under the chosen trajectory convention. Do not infer the unrestricted planar algorithm from the nondegenerate construction alone.

## Related results

Asarin and Maler later observed that, because PCD systems can make Zeno runs, every set of the arithmetical hierarchy is recognized by a PCD system of some finite dimension. The decidability in dimension two was extended to piecewise-Hamiltonian systems by Cerans and Viksna and to simple planar differential inclusions by Asarin, Schneider and Yovine.

## Sources

- Shankara Narayanan Krishna and Ashutosh Trivedi, [*Hybrid Automata for Formal Modeling and Verification of Cyber-Physical Systems*](https://arxiv.org/pdf/1503.04928v1#page=15), *Journal of the Indian Institute of Science* 93(3) (2013), §IV-C, p. 15 of arXiv:1503.04928v1, for the dimension threshold and the extensions in the background.
- Eugene Asarin, Oded Maler and Amir Pnueli, [*Reachability analysis of dynamical systems having piecewise-constant derivatives*](https://doi.org/10.1016/0304-3975(94)00228-B), *Theoretical Computer Science* 138(1) (1995), 35–65. References follow [Maler’s copy dated November 10, 1994](https://www-verimag.imag.fr/PEOPLE/Oded.Maler/Papers/pcd.pdf): §§2–3, pp. 8–11, for rational input and planar assumptions; Theorem 6, pp. 20–21, for planar point reachability and the limiting-target caveat; Theorem 18 and Corollary 19, p. 37, for dimension three.
- Eugene Asarin and Oded Maler, [*Achilles and the Tortoise Climbing Up the Arithmetical Hierarchy*](https://doi.org/10.1006/jcss.1998.1601), *Journal of Computer and System Sciences* 57(3) (1998), 389–398, [Theorem 7 and §6, p. 20 of Maler’s copy](https://www-verimag.imag.fr/PEOPLE/Oded.Maler/Papers/jour-achil.pdf#page=20), for recognition in finite dimension.
