# Left Kan extensions in a bicategory: definition

Let $f:a\to b$ and $g:a\to c$ be 1-cells. A left extension consists of $h:b\to c$ and a 2-cell $u:g\Rightarrow hf$. It is a left Kan extension if for each other extension $(k,v)$ there is a unique 2-cell $h\Rightarrow k$ whose whiskering by $f$, composed after $u$, equals $v$.

Source: Mathlib, [`CategoryTheory.Bicategory.LeftExtension.IsKan`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Kan/IsKan.lean#L58 "CategoryTheory.Bicategory.LeftExtension.IsKan").
