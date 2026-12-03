# Real tests and complex tests give the same complex vector distributions

For a Hausdorff complex topological vector space F and m finite or infinity, restriction from complex-linear D^m(Omega,C)→F to real tests is a topological complex-linear isomorphism onto the real-linear distribution carrier. The inverse is T_C(phi+i psi)=T_R(phi)+i T_R(psi). Use compact-convergence topologies on both carriers.

## Proof sketch

Real and imaginary parts give a topological real direct-sum decomposition of the test space; at each support stage the derivative seminorms give both comparisons, and induction gives the full topology. The formula is complex-linear, and continuous images of compact sets under real/imaginary parts prove both operator-topology comparisons.

## Depends on

- [Vector-valued distributions with compact convergence](vector-distribution.md)
- [Test functions of fixed regularity](../test-function-spaces/smooth-test-function-space.md)
- [The bounded-convergence operator topology](../../banach-spaces/duality-and-weak-topologies/locally-convex-spaces/theory/duality/bounded-convergence-operator-space.md)

## Sources

- Laurent Schwartz, Théorie des distributions à valeurs vectorielles.I, Annales de l’Institut Fourier7 (1957),1–141 — [source edition](https://www.numdam.org/item/AIF_1957__7__1_0.pdf), ChapterI §2,pp.49–51,real/complex scalar tests and vector distribution carrier.
- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/TestFunction.lean), actual scalar-valued regularity/support carrier and compact-stage topology.
