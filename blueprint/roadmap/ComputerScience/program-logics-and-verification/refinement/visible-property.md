# Visible Property

The visible projection of a specification's runs, closed under adding and removing
stuttering steps: a visible behavior `v` is admitted when some run in
`specificationProperty` projects to a word stutter equivalent to `v`
(`Cslib.LTL.Word.StutterEquiv Eq`). The equivalence is witnessed by matching positive finite
constant blocks; the blocks can also represent a constant visible projection. If `F` is empty,
no visible behavior is admitted. Here `L` is an arbitrary set of runs; see
`refinementMapping_implements` for the stutter-invariance hypothesis that makes it a
specification property in the paper's sense.
