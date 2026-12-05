# The tensor comparison with an arbitrary product

Let $R,S$ be commutative semirings with an $R$-algebra structure on $S$. Let $N$ carry $R$- and $S$-semimodule structures with $r n=(\operatorname{algebraMap}(r))n$, and let $(M_i)_{i\in I}$ be any family of $R$-semimodules. The canonical $S$-linear map $\Pi_N:N\otimes_R\prod_iM_i\to\prod_i(N\otimes_RM_i)$ sends $n\otimes(m_i)$ to $(n\otimes m_i)_i$. The index set is arbitrary, including empty.

## Native scope

The exact pinned declaration is `TensorProduct.piRightHom`. Its full signature is:

```lean
TensorProduct.piRightHom.{u_1, u_2, u_3, u_4, u_5} (R : Type u_1) [CommSemiring R] (S : Type u_2) [CommSemiring S]
  [Algebra R S] (N : Type u_3) [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N] {ι : Type u_4}
  (M : ι → Type u_5) [(i : ι) → AddCommMonoid (M i)] [(i : ι) → Module R (M i)] :
  TensorProduct R N ((i : ι) → M i) →ₗ[S] (i : ι) → TensorProduct R N (M i)
```

## Sources

- The mathlib Community, mathlib4 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [TensorProduct.piRightHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Pi.lean#L54), complete declaration and implementation.
