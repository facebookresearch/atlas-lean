# The degree of an isogeny

For an isogeny `φ : W₁ → W₂` of elliptic curves over a field
`F`, the dimension of the function field `F(W₁)` over the image of `φ^* : F(W₂) → F(W₁)`
(`Module.finrank`, which is `0` if the extension is infinite); the zero isogeny has degree `0`.

Silverman (*The Arithmetic of Elliptic Curves*, 2nd ed., §II.2 and §III.4; cited as stated) defines
the degree over an algebraic closure `F̄`, as `[F̄(W₁) : φ^* F̄(W₂)]`; here the function fields are
taken over `F` itself.
