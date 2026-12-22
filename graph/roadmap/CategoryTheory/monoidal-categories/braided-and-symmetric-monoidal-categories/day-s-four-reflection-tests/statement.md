# Day's four reflection tests

Let $L:D\rightleftarrows C:R$ be an adjunction $L\dashv R$ with $R$ fully faithful, $D$ symmetric monoidal closed, and unit $u:1\to RL$. Write $[d,e]$ for the internal hom in $D$ and $1_e$ for the identity of $e$. The following four conditions are equivalent, each quantified over every $c\in C$ and every relevant $d,e\in D$: the unit at $[d,Rc]$ is invertible; precomposition by $u_d$ gives an isomorphism $[RLd,Rc]\to[d,Rc]$; $L(u_d\otimes 1_e)$ is invertible; and $L(u_d\otimes u_e)$ is invertible.

Source: Mathlib, [`CategoryTheory.Monoidal.Reflective.isIso_tfae`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Braided/Reflection.lean#L90 "CategoryTheory.Monoidal.Reflective.isIso_tfae").
