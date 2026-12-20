# The sifted category condition

A category $C$ is sifted if it is nonempty and its diagonal functor $C\to C\times C$ is final. The diagonal repeats each object and arrow in both coordinates. Finality here means that for any $x,y$ the category of pairs $x\to z\leftarrow y$ is nonempty and connected by zigzags; a map of pairs must commute with both legs.

Source: Mathlib, [`CategoryTheory.IsSifted`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Sifted.lean#L57 "CategoryTheory.IsSifted").
