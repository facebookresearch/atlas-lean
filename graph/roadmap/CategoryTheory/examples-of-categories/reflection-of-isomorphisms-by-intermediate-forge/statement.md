# Reflection of isomorphisms by intermediate forgetful functors

Let $C,D$ be concrete categories with underlying-set functors to the same universe, and let $U:C\to D$ be their forgetful functor, so that forgetting after $U$ agrees with forgetting from $C$. Suppose an arrow of $C$ is invertible whenever its underlying function is bijective. Then $U$ reflects isomorphisms: an arrow $f$ of $C$ is invertible whenever $U(f)$ is invertible in $D$.

Source: Mathlib, [`CategoryTheory.reflectsIsomorphisms_forget₂`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ConcreteCategory/ReflectsIso.lean#L38 "CategoryTheory.reflectsIsomorphisms_forget₂").
