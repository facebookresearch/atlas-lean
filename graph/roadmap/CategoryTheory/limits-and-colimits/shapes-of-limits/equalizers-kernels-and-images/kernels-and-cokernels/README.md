# Kernels and cokernels

In a category with zero morphisms, an arrow f:X → Y has a kernel if the pair consisting of f and the zero arrow from X to Y has an equalizer: there is a universal arrow into X whose composite with f is zero.

## Idea

With zero morphisms available, an equalizer can express the requirement that an arrow be killed by f. Reversing arrows exchanges that construction with its cokernel counterpart.

## Statements

- [Existence of a kernel](existence-of-a-kernel.md) — `CategoryTheory.Limits.HasKernel`.
- [Existence of a cokernel](existence-of-a-cokernel.md) — `CategoryTheory.Limits.HasCokernel` gives the dual universal property, using a coequalizer instead of an equalizer.

## In Mathlib

- [Converting a cokernel cofork by taking opposites](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Opposites/Kernels.lean#L37 "CategoryTheory.Limits.CokernelCofork.IsColimit.ofπOp")
- [A kernel comparison for a pullback square](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Kernels.lean#L41 "CategoryTheory.Limits.isIso_kernel_map_of_isPullback")
