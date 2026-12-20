# Guitart exact squares

Let T:C₁ → C₂, L:C₁ → C₃, R:C₂ → C₄ and B:C₃ → C₄ be functors, with a natural transformation w:R ∘ T ⇒ B ∘ L. The square is Guitart exact when, for every X in C₂, Y in C₃ and arrow g:R(X) → B(Y), its category of factorizations through w is connected. Its objects are triples (Z,a,b) with a:X → T(Z), b:L(Z) → Y and B(b) ∘ w(Z) ∘ R(a) = g. Its arrows are maps between the Zs compatible with a and b.

## Idea

Connectedness requires at least one such factorization. Two choices need not agree or be isomorphic: a zigzag of compatible maps suffices.

## Statements

- [Guitart exact squares](statement.md) — `CategoryTheory.TwoSquare.GuitartExact`.
