# Exactness as equality of image and kernel

In an abelian category, a short complex $A\xrightarrow{f}B\xrightarrow{g}C$ is exact exactly when the image subobject of $f$ equals the kernel subobject of $g$ in $B$.

## Idea

It is equality as subobjects of the same middle object that matters. An abstract isomorphism of the two carriers need not identify their embeddings.

## Statements

- [Exactness as equality of image and kernel — statement](statement.md) (`CategoryTheory.ShortComplex.exact_iff_image_eq_kernel`)

## In Mathlib

- [Detect exactness by vanishing of homology when it exists (`CategoryTheory.ShortComplex.exact_iff_isZero_homology`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ShortComplex/Exact.lean#L56 "CategoryTheory.ShortComplex.exact_iff_isZero_homology")
