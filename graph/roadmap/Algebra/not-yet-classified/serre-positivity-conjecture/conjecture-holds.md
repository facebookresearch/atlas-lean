# Serre's positivity conjecture

The statement that for every regular local ring `R` and all prime
ideals `P` and `Q` of `R` such that `(R ⧸ P) ⊗[R] (R ⧸ Q)` has finite length and
`ringKrullDim (R ⧸ P) + ringKrullDim (R ⧸ Q) = ringKrullDim R`, the integer
`intersectionMultiplicity R (ModuleCat.of R (R ⧸ P)) (ModuleCat.of R (R ⧸ Q))` is positive. For
`M N : ModuleCat R`, `intersectionMultiplicity R M N` is
`∑ᶠ i : ℕ, (-1) ^ i * (Module.length R (torModule R M N i)).toNat`, where `torModule R M N i` is
`Torᵢᴿ(M, N)`.

Kurano and Roberts (2000, Introduction) write that Serre proved the positivity conjecture "for
equicharacteristic local rings and unramified rings of mixed characteristic, leaving open the case
in which R is a ramified regular local ring of mixed characteristic", and continue (reference
numbers omitted): "The vanishing conjecture was proven about ten years ago by Roberts and Gillet and
Soulé using K-theoretic methods. Recently, Gabber (see Berthelot, Hochster, or Roberts) proved the
nonnegativity conjecture using a recent result on resolution of singularities of de Jong." A proof
is claimed in the unrefereed preprint OpenAI, "Positivity of Serre's Intersection Multiplicity" (23
September 2026, released in the openai/math repository), Theorem 1.1, and, for prime ideals of a
ramified regular local ring of mixed characteristic, in the unrefereed preprint L. Ma, "A short
proof of Serre positivity", arXiv:2611.31796 (2026), Theorem 1.1.

## Sources

- J.-P. Serre, Algèbre locale · Multiplicités, Lecture Notes in Math. 11, Springer, 1975, https://doi.org/10.1007/978-3-540-37123-6; K. Kurano and P. C. Roberts, The positivity of intersection multiplicities and symbolic powers of prime ideals, Compositio Math. 122(2) (2000), 165–182, https://doi.org/10.1023/A:1001741230307; OpenAI, Positivity of Serre's Intersection Multiplicity (preprint, 23 September 2026), Theorem 1.1, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Positivity-of-Serres-Intersection-Multiplicity-September-23-2026/paper.pdf; L. Ma, A short proof of Serre positivity, arXiv:2611.31796 (2026), https://arxiv.org/abs/2611.31796.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
