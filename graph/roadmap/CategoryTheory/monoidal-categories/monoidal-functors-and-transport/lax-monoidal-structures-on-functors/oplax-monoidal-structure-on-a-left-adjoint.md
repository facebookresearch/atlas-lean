# The oplax monoidal structure on a left adjoint

Let $C$ and $D$ be monoidal categories with tensor units $I_C$ and $I_D$. Fix $F:C\to D$ and $G:D\to C$ with $F\dashv G$ ([Adjunction between functors](../../../adjunctions-and-kan-extensions/adjunction.md)). Write $\eta_X:X\to G(FX)$ for the unit and denote the adjunction bijections by

$$
\Phi_{X,A}:\operatorname{Hom}_D(FX,A)\longrightarrow\operatorname{Hom}_C(X,GA)
$$

for $X$ in $C$ and $A$ in $D$. Suppose $G$ is lax monoidal ([Lax monoidal structures on functors](statement.md)), with unit $u:I_C\to G(I_D)$ and tensor maps $m_{A,B}:GA\otimes GB\to G(A\otimes B)$ for $A,B$ in $D$.

The induced oplax monoidal structure on $F$ has unit comparison

$$
\Phi_{I_C,I_D}^{-1}(u): F(I_C)\longrightarrow I_D
$$

and, for $X,Y$ in $C$, tensor comparison

$$
\Phi_{X\otimes Y,FX\otimes FY}^{-1}\!\left(m_{FX,FY}\circ(\eta_X\otimes\eta_Y)\right):
F(X\otimes Y)\longrightarrow FX\otimes FY.
$$

The tensor comparison is natural in both arguments. These maps satisfy the oplax associativity and left and right unit laws. Neither comparison is required to be invertible.

## Sources

- Mathlib, [`CategoryTheory.Adjunction.leftAdjointOplaxMonoidal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Functor.lean#L1035-L1082 "CategoryTheory.Adjunction.leftAdjointOplaxMonoidal"), with the [oplax monoidal structure fields](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Functor.lean#L250-L274 "CategoryTheory.Functor.OplaxMonoidal").
