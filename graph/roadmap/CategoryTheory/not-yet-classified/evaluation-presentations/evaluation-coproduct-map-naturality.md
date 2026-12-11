# Evaluation Coproduct Map naturality

Suppose `C` has coproducts indexed by every hom-set of the category `I`, supplying
the specific evaluation left adjoints. Given
diagrams `F`, `G`, maps `e(k) : A(k) → F(k)`, `e′(k) : B(k) → G(k)`, a diagram
morphism `φ : F → G` and maps `a(k) : A(k) → B(k)`, assume
`a(k) ≫ e′(k) = e(k) ≫ φ(k)` for every `k`. Assume separately that both outer
coproducts of left-adjoint objects exist;
then `∐_k L_k(a(k)) ≫ assemble(e′) = assemble(e) ≫ φ`.
