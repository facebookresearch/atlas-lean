# Bidirectional lenses

Fischer, Hu and Pacheco study when a total put function can serve in a
well-behaved lens (not read; unverified). They state that the put determines the get if one exists,
but the get need not determine the put (not read; unverified). The paper gives examples separating
surjectivity from source stability, injectivity in the view from view
determination, and PutTwice from PutPut (not read; unverified).

- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)
- [Creation-aware bidirectional lenses and lens composition](omega-lenses-and-composition.md)
- [Creation-aware lenses restrict to ordinary well-behaved and total lenses](omega-lenses-restrict-to-ordinary-lenses.md)
- [Composition preserves well-behaved creation-aware lenses](composition-preserves-well-behaved-omega-lenses.md)
- [Composition preserves total creation-aware lenses](composition-preserves-total-omega-lenses.md)
- [Composition preserves well-behaved and total lenses](lens-composition-preserves-well-behaved-and-total.md)

## Conditions on put

- [Source stability of a lens put](lens-put-source-stability.md)
- [View determination for a lens put](lens-put-view-determination.md)
- [Surjectivity of a lens put](lens-put-surjectivity.md)
- [Injectivity of a lens put in the view](lens-put-injectivity.md)
- [PutTwice law for lenses](lens-put-twice.md)

## Characterizations

- [GetPut implies source stability](lens-getput-implies-source-stability.md)
- [PutGet implies view determination](lens-putget-implies-view-determination.md)
- [A well-behaved lens satisfies PutTwice](well-behaved-lens-satisfies-put-twice.md)
- [Source stability and view determination characterize lens puts](source-stability-and-view-determination-characterize-lens-put.md)
- [Put surjectivity and PutTwice imply source stability](lens-put-surjectivity-and-put-twice-imply-source-stability.md)
- [Put injectivity and PutTwice imply view determination](lens-put-injectivity-and-put-twice-imply-view-determination.md)
- [Equivalent criteria for a well-behaved lens put](equivalent-criteria-for-well-behaved-lens-put.md)
- [Put functions of very well-behaved lenses](put-functions-of-very-well-behaved-lenses.md)

## Sources

Source: [S. Fischer, Z. Hu and H. Pacheco, *A clear picture of lens laws (functional pearl)*, in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223 (Section 1, Example 1 (two puts for one get); Section 3 (SourceStability, PutSurjectivity, ViewDetermination, PutInjectivity, PutTwice, the putShift, putSum and putChanges examples) and Proposition 1; Section 4, Theorem 1 with proof; Section 5, Theorem 2 with proof and the remark adding PutPut)][fischer2015lenslaws].

- [S. Fischer, Z. Hu and H. Pacheco, "A clear picture of lens laws (functional pearl)", in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223, authors' copy — readable copy](https://zhenjiang888.github.io/pub/mpc15.pdf)

[fischer2015lenslaws]: https://doi.org/10.1007/978-3-319-19797-5_10
