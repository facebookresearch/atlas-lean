# The integral native pair family as a degreewise short exact sequence

Use the unnormalized integral singular-chain model in $\mathrm{Ab}$ with the lifted integer coefficient object, and the canonical comparisons with the native functors. For an embedding pair $P$, the native short-complex family identifies with $0\to C_*(P.\mathrm{snd})\to C_*(P.\mathrm{fst})\to C_*(P.\mathrm{fst})/\operatorname{im}C_*(P.\mathrm{map})\to0$. It is short exact in every degree and split as groups in every degree; a chain splitting is not asserted.

## Proof sketch

Use the simplex-sum and embedding-image comparisons. The inclusion is a subbasis inclusion, and the complementary subbasis gives a degreewise group retraction. The quotient-class map is onto and has precisely that subbasis subgroup as kernel. Faces preserve the image subgroup, so both maps are chain maps. The native short-complex definition has these very maps; its checked short-exact theorem gives the abstract complex-category witness.

## Depends on

- [Relative singular chains as the concrete integral quotient](../integral-native-model-comparisons/integral-relative-cokernel-model.md)
- [The chain image of an arbitrary embedding pair](../integral-native-model-comparisons/embedding-pair-image-model.md)
- [Short exact sequences of chain complexes](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/canonical-cycles-image-and-homology-sequences/chain-complex-methods/short-exact-sequence-chain-complexes.md)
- [The native short-complex family of singular pairs](../../../../not-yet-classified/relative-homology/pair-short-exact-family/singular-pair-short-complex-functor.md)

## Proof depends on

- [Short exactness of the native singular pair complex](../../../../not-yet-classified/relative-homology/pair-short-exact-family/singular-pair-short-complex-short-exact.md)
- [Cokernel Sequence short Exact](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/functorial-cokernel-sequences/cokernel-sequence-short-exact.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section2.1 pp.116–117, full lifting definition and proof of Theorem2.16; pp.117–118, relative class formula, naturality of pair maps and degree-zero termination.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-homology-connecting-sequence.json).
