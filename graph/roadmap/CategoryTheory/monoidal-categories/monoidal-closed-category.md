# Monoidal closed category

Let $\mathcal C$ be a monoidal category. A **right monoidal closed structure** supplies, for every
object $X$, a chosen functor $H_X:\mathcal C\to\mathcal C$ and a chosen adjunction

$$
X\otimes-\;\dashv\;H_X.
$$

Writing $[X,Y]=H_X(Y)$, the adjunction gives natural bijections

$$
\operatorname{Hom}_{\mathcal C}(X\otimes A,B)
\;\cong\;\operatorname{Hom}_{\mathcal C}(A,[X,B]).
$$

The choice of right adjoint and adjunction is part of the structure, rather than merely a
proposition asserting their existence. No braiding, symmetry, finite-limit or cartesian-product
assumption is made. When the tensor is the cartesian product, $[X,B]$ is the exponential $B^X$.

## Sources

- Mathlib, [`CategoryTheory.MonoidalClosed`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L46 "CategoryTheory.MonoidalClosed"),
  `Mathlib.CategoryTheory.Monoidal.Closed.Basic`, with its constituent `Closed` structure at lines
  38–43, at the pinned revision.
