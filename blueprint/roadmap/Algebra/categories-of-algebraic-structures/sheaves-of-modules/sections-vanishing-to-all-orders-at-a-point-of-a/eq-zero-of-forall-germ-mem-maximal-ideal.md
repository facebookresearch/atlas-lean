# Eq zero of forall germ mem maximal Ideal pow smul top

Let `X` be an integral locally noetherian scheme, `x` a point of `X` with local ring
`𝒪_{X,x}` and maximal ideal `𝔪_x`, and `E` a sheaf of modules on `X` that is locally free of rank
`r`. Let `s` be a global section of `E` whose germ `s_x` lies in `𝔪_x^{n+1} E_x` for every `n`:
its restriction to every infinitesimal neighbourhood `Spec 𝒪_{X,x}/𝔪_x^{n+1}` of `x`, the image
of `s_x` in `E_x / 𝔪_x^{n+1} E_x`, is zero. Then `s = 0`.

The proof applies Krull's intersection theorem (Stacks, Lemma 10.51.4, Tag 00IP) to the finitely
generated `𝒪_{X,x}`-module `E_x`. It is the form, at a point of an integral scheme, of the
injectivity of the restriction to the infinitesimal neighbourhoods of the unit section in the
proof of Lemme 1.4.2 of the chapter « L'image directe » of Moret-Bailly, *Pinceaux de variétés
abéliennes*, Astérisque 129 (1985), p. 129.
