# Contractibility is undecidable in dimension four

There is no algorithm that takes a finite simplicial complex $\Delta$ of dimension four, given by its list of faces, and always decides whether its geometric realization $|\Delta|$ is contractible. In particular, allowing all inputs of dimension at most four does not give a decidable problem.

## Expansion

Statement prerequisites:

- [Finite abstract simplicial complex](../rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Contractible space](../../../Topology/algebraic-topology/homotopy-theory/contractibility-and-local-contractibility/contractible-space.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

Proof prerequisites:

- [Elementary collapses](../../../TheoryOfComputation/np-completeness/number-and-packing-problems/geometric-topological-and-algebraic-problems/elementary-collapse.md)

## Sources

- Aaron Chen, Florian Frick and Anne Shiu, [*Neural codes, decidability, and a new local obstruction to convexity*](https://doi.org/10.1137/18M1186563), SIAM Journal on Applied Algebra and Geometry 3 (2019), 44–66. [arXiv:1803.11516v2](https://arxiv.org/abs/1803.11516v2), Lemma 4.2 (dimension four) and Lemma 5.5 (elementary collapses preserve homotopy type).
- Martin Tancer, [*Recognition of collapsible complexes is NP-complete*](https://doi.org/10.1007/s00454-015-9747-1), Discrete & Computational Geometry 55 (2016), 21–38. In [arXiv:1211.6254v2](https://arxiv.org/abs/1211.6254v2), Appendix A, Theorem 11 (Novikov) states the result for a dimension bound $d\geq 5$; the paragraph after the proof sketch beginning “The dimension 5” lowers the bound to four.
