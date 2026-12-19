# Relative derivations of presheaves of commutative rings

Let $F:C\to D$ be a functor, $S$ and $R$ presheaves of commutative rings on $C$ and $D$, respectively, and $M$ a presheaf of $R$-modules on $D$. Let $\phi:S\to R\circ F^{\mathrm{op}}$ be a morphism of ring presheaves. A derivation relative to $\phi$ consists of additive maps $d_U:R(U)\to M(U)$ for objects $U$ of $D$. They satisfy $d_U(ab)=a\,d_U(b)+b\,d_U(a)$ and commute with every restriction map. For every object $V$ of $C$ and $s\in S(V)$ one also requires $d_{F(V)}(\phi_V(s))=0$.

## Idea

A section can be restricted before or after being differentiated. These two routes must agree for the family to describe presheaf data rather than unrelated derivations at each object. The final condition specifies which sections are to behave as constants.

Source: Mathlib, [`PresheafOfModulesOfCommRing.Derivation`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/Differentials/Presheaf.lean#L56 "PresheafOfModulesOfCommRing.Derivation").

## Statements

- [Relative derivations of presheaves of commutative rings](statement.md)
