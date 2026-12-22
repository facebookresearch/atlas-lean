# Monoidal natural transformations

Let $F,G:C\to D$ be lax monoidal functors and $t:F\to G$ a natural transformation. Write $I_C,I_D$ for the tensor units, $e_F:I_D\to F(I_C)$ and $e_G:I_D\to G(I_C)$ for the unit comparisons, and $\mu^F,\mu^G$ for the tensor comparisons. The transformation is monoidal when $t_{I_C}\circ e_F=e_G$ and $t_{X\otimes Y}\circ\mu^F_{X,Y}=\mu^G_{X,Y}\circ(t_X\otimes t_Y)$ for all objects $X,Y$ of $C$.

## Idea

Naturality handles ordinary arrows of $C$. The two additional equations concern the tensor and unit comparisons, which need not themselves be images of arrows of $C$.

## Statements

- [Monoidal natural transformations](statement.md) (`CategoryTheory.NatTrans.IsMonoidal`)
