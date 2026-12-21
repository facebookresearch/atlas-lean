# Testing kernel preservation by its comparison

Let $G:C\to D$ preserve zero morphisms between categories with zero morphisms. Given $f:X\to Y$, suppose the kernels of $f$ and $G(f)$ exist. If the canonical comparison $G(\ker f)\to\ker G(f)$ is an isomorphism, then $G$ preserves the limit of the parallel pair consisting of $f$ and the zero map from $X$ to $Y$.

Source: Mathlib, [`CategoryTheory.Limits.PreservesKernel.of_iso_comparison`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Shapes/Kernels.lean#L124 "CategoryTheory.Limits.PreservesKernel.of_iso_comparison").
