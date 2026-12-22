# An internal sum indexed by pairs of eigenvalues

Let $E$ be a finite-dimensional inner product space over a real- or complex-like field $K$. If two $K$-linear endomorphisms $A,B$ are symmetric and commute, the intersections $\ker(A-βI)∩\ker(B-αI)$ indexed by $(α,β)∈K^2$ form an internal direct sum of $E$. Here $I$ is the identity and symmetry means moving the operator to the other argument leaves the inner product unchanged. Thus each vector has a unique family of components, one in each simultaneous eigenspace and only finitely many nonzero, whose sum is that vector.

Source: Mathlib, [`LinearMap.IsSymmetric.directSum_isInternal_of_commute`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/JointEigenspace.lean#L110 "LinearMap.IsSymmetric.directSum_isInternal_of_commute").
