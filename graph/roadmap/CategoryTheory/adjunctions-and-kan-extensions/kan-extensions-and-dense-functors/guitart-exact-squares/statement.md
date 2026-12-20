# Guitart exact squares

Let T:C₁ → C₂, L:C₁ → C₃, R:C₂ → C₄ and B:C₃ → C₄ be functors, with a natural transformation w:R ∘ T ⇒ B ∘ L. The square is Guitart exact when, for every X in C₂, Y in C₃ and arrow g:R(X) → B(Y), its category of factorizations through w is connected. Its objects are triples (Z,a,b) with a:X → T(Z), b:L(Z) → Y and B(b) ∘ w(Z) ∘ R(a) = g. Its arrows are maps between the Zs compatible with a and b.

Source: Mathlib, [`CategoryTheory.TwoSquare.GuitartExact`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/GuitartExact/Basic.lean#L208 "CategoryTheory.TwoSquare.GuitartExact").
