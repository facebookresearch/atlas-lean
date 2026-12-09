# BLP and AIP solvability for promise CSPs

Given a finite promise template, can one tell whether a particular relaxation will correctly decide *every* instance? For AIP and BLP separately, the answer is no even if the left domain has at most two elements. For their combination, BLP+AIP, a left domain of size at most five suffices. These are limits on recognizing templates, not on solving the linear equations of one instance.

## From equations to minions

- [The basic integer program for a homomorphism](basic-integer-program.md)
- [Relaxation algorithms and the templates they solve](relaxation-solvability.md)
- [The affine integer minion](affine-integer-minion.md)
- [The basic linear programming minion](basic-linear-minion.md)
- [The minion of compatible BLP and AIP pairs](compatible-pair-minion.md)
- [Minion homomorphisms characterize relaxation solvability](minion-characterization.md)

## From tilings to finite templates

- [Representing bounded-arity minors by a promise template](bounded-arity-template.md)
- [Undecidability of tiling the quadrant with an origin constraint](seeded-quadrant-tiling.md)
- [A tile system with no computable quadrant tiling](noncomputable-quadrant-tiling.md)
- [Undecidability for the grid with doubling relations](doubling-grid-tiling.md)

## Recognizing templates and finding witnesses

- [AIP solvability is undecidable on left domains of size at most two](aip-solvability-undecidable.md)
- [BLP solvability is undecidable on left domains of size at most two](blp-solvability-undecidable.md)
- [BLP+AIP solvability is undecidable on left domains of size at most five](combined-solvability-undecidable.md)
- [AIP and BLP can lack a computable minion rounding rule](noncomputable-rounding.md)
- [Families of relaxation rounding problems are TFNP-hard](hardness-of-rounding.md)
