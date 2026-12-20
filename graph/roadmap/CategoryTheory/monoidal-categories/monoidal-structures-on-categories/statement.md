# Monoidal structures on categories

A monoidal structure on $C$ consists of a bifunctor $\otimes$, a unit object $I$, and natural isomorphisms $(X\otimes Y)\otimes Z\cong X\otimes(Y\otimes Z)$, $I\otimes X\cong X$, and $X\otimes I\cong X$. Tensoring arrows in one variable gives the two whiskerings, whose composite is their tensor. The associator satisfies the pentagon, and the associator and unitors satisfy the triangle law.

Source: Mathlib, [`CategoryTheory.MonoidalCategory`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Category.lean#L161 "CategoryTheory.MonoidalCategory").
