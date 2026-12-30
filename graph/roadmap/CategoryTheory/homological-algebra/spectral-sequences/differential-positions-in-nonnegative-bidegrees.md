# Differential positions in nonnegative bidegrees

Let $u=(u_1,u_2)\in\mathbb Z^2$ be a shift for a [spectral sequence page](pages-and-indexing.md) indexed by pairs of nonnegative integers. For $a=(a_1,a_2)$ and $b=(b_1,b_2)$ in $\mathbb N^2$, the shape with shift $u$ allows a differential from $a$ to $b$ if and only if

$$
a_1+u_1=b_1\qquad\text{and}\qquad a_2+u_2=b_2.
$$

Both equalities are in $\mathbb Z$. If a shifted coordinate is negative, there is no target in $\mathbb N^2$. An allowed position need not carry a nonzero differential.

Source: Mathlib, [`ComplexShape.spectralSequenceNat_rel_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/SpectralSequence/ComplexShape.lean#L41-L42 "ComplexShape.spectralSequenceNat_rel_iff").
