# Kernel presentation agrees with finite free presentation over a ring

For a ring $R$ and left $R$-module $M$, the finite-generator kernel-presentation predicate holds if and only if there are $m,n\in\mathbb N$ and maps $R^m\to R^n\xrightarrow q M\to0$ with $q$ surjective and image equal to kernel. Both ranks may be zero.

## Proof sketch

The forward implication is the existing finite-presentation ladder. Conversely the first finite free module has finitely generated image, equal to $\ker q$; apply the exact native finite-free quotient result. This establishes the ring interpretation without asserting the same interpretation for arbitrary semirings.

## Depends on

- [Finite-generator kernel-presentation data](finite-generator-kernel-presentation.md)
- [module](../../module.md)

## Proof depends on

- [FPladder](../../finite-presentations-and-tensor-products/finite-presentation-right-exact-free-ladder.md)
- [A finite free quotient with finite kernel is finitely presented](finite-free-quotient-kernel-presentation.md)

## Sources

- The mathlib Community, mathlib4 at the pinned revision — [source construction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/FinitePresentation.lean#L68); the comparison or finite-list consequence follows from the explicit construction and proof inputs above.
