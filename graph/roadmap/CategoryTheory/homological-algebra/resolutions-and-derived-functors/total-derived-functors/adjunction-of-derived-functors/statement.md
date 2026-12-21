# Adjunction of derived functors

Let $G:C_1\to C_2$ be left adjoint to $F:C_2\to C_1$. Let $L_1:C_1\to D_1$ and $L_2:C_2\to D_2$ be localization functors. Let $G'$ be a left derived functor of $L_2G$ along $L_1$ with comparison $\alpha:G'L_1\to L_2G$, and $F'$ a right derived functor of $L_1F$ along $L_2$ with comparison $\beta:L_1F\to F'L_2$. Suppose postcomposing $\alpha$ by $F'$ and $\beta$ by $G'$ still exhibits the corresponding left and right derived functors. Then there is an adjunction $G'\dashv F'$.

Source: Mathlib, [`CategoryTheory.Adjunction.derived`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/Derived/Adjunction.lean#L140 "CategoryTheory.Adjunction.derived").
