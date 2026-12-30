# Real Blum–Shub–Smale halting sets have at most countably many connected components

Let $n \ge 1$ be an integer and $S \subseteq \mathbb R^n$ a halting set: some Blum–Shub–Smale machine over $\mathbb R$ with real constants halts on an input $x \in \mathbb R^n$ exactly when $x \in S$.

Then $S$ has at most countably many connected components, that is, maximal connected subsets in the Euclidean topology. This includes the empty set, which has no components.

## Depends on

- [Blum-Shub-Smale machines and their halting problems](../../../TheoryOfComputation/computability/blum-shub-smale-machines-and-real-halting-problems/blum-shub-smale-machines-their-halting-problems.md)
- [Halting domain of a Blum–Shub–Smale machine](../../../TheoryOfComputation/computability/blum-shub-smale-machine-execution/halting-domain.md)
- [Connected sets](../../../Topology/general-topology/connectedness/connected-sets/connected-sets.md)

## Proof depends on

- [Basic semialgebraic sets](basic-semialgebraic-set.md)
- [Connected components of a basic semialgebraic set](../../../ComputerScience/computational-geometry/convex-hull-algorithms/connected-components-of-a-basic-semialgebraic-set.md)

## Expansion

The missing prerequisite is the Blum–Shub–Smale countable-union theorem: every halting set in $\mathbb R^n$ is a countable union of basic semialgebraic subsets of $\mathbb R^n$.

## Sources

- A. Arbieto and C. Matheus, "Decidability of chaos for some families of dynamical systems", Foundations of Computational Mathematics 4 (2004), no. 3, https://doi.org/10.1007/s10208-003-0085-y; read in arXiv:math/0212101v2 (Theorem A in the introduction, the definitions and Proposition 2.5 in Section 2, and the proof of Theorem A in Section 3 of arXiv:math/0212101v2).
