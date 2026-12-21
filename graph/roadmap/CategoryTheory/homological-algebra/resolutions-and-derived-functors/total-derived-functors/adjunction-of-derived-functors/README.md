# Adjunction of derived functors

Let $G:C_1\to C_2$ be left adjoint to $F:C_2\to C_1$. Let $L_1:C_1\to D_1$ and $L_2:C_2\to D_2$ be localization functors. Let $G'$ be a left derived functor of $L_2G$ along $L_1$ with comparison $\alpha:G'L_1\to L_2G$, and $F'$ a right derived functor of $L_1F$ along $L_2$ with comparison $\beta:L_1F\to F'L_2$. Suppose postcomposing $\alpha$ by $F'$ and $\beta$ by $G'$ still exhibits the corresponding left and right derived functors. Then there is an adjunction $G'\dashv F'$.

## Idea

These extra assumptions allow the original unit and counit to factor through the two derived composites. Their triangle identities then descend by uniqueness.

## Statements

- [Adjunction of derived functors](statement.md) (`CategoryTheory.Adjunction.derived`)
