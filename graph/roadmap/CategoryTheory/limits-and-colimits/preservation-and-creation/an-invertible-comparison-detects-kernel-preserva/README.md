# An invertible comparison detects kernel preservation

Let $G:C\to D$ preserve zero morphisms between categories with zero morphisms. Given $f:X\to Y$, suppose the kernels of $f$ and $G(f)$ exist. If the canonical comparison $G(\ker f)\to\ker G(f)$ is an isomorphism, then $G$ preserves the limit of the parallel pair consisting of $f$ and the zero map from $X$ to $Y$.

## Idea

The mapped kernel inclusion is killed by $G(f)$ because $G$ preserves zero. Its factorisation through the target kernel is the comparison; when that map is invertible, the mapped fork inherits the kernel’s universal property.

## Statements

- [Testing kernel preservation by its comparison](testing-kernel-preservation-by-its-comparison.md) — `CategoryTheory.Limits.PreservesKernel.of_iso_comparison`.
- [Comparison for a preserved kernel](comparison-for-a-preserved-kernel.md) — `CategoryTheory.Limits.PreservesKernel.iso`. This serves the converse direction: when the kernel is preserved, the two kernel objects are canonically isomorphic.
