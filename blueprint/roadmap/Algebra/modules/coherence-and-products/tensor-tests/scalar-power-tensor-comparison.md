# The scalar-power tensor comparison

Let $R,S$ be commutative semirings with an $R$-algebra structure on $S$. Let $N$ have compatible $R$- and $S$-semimodule structures, so $rn=(\operatorname{algebraMap}(r))n$. For every index set $I$, the canonical $S$-linear map $\chi_N^I:N\otimes_RR^I\to N^I$ sends $n\otimes a$ to $(a(i)n)_i$. The index set is arbitrary, including empty.

## Native scope

The exact pinned declaration is `TensorProduct.piScalarRightHom`. Its full signature is:

```lean
TensorProduct.piScalarRightHom.{u_1, u_2, u_3, u_4} (R : Type u_1) [CommSemiring R] (S : Type u_2) [CommSemiring S]
  [Algebra R S] (N : Type u_3) [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N] (ι : Type u_4) :
  TensorProduct R N (ι → R) →ₗ[S] ι → N
```

## Sources

- The mathlib Community, mathlib4 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [TensorProduct.piScalarRightHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Pi.lean#L134), complete declaration and implementation.
