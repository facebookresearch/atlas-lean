# Inducing a category along an object map

Given a type $C$, a category $D$ and an object function $F:C\to D$, the induced category uses $C$ as its object type and uses the arrows $F(x)\to F(y)$ of $D$ as its arrows from $x$ to $y$. Its identities and composites come from $D$.

Source: Mathlib, [`CategoryTheory.InducedCategory`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/InducedCategory.lean#L45 "CategoryTheory.InducedCategory").
