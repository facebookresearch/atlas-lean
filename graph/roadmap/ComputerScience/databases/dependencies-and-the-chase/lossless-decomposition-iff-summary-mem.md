# The lossless-join tableau test

Over a finite attribute type `A` with decidable equality,
linearly ordered variables `V` and values `D` with decidable equality, with an embedding
`e : V ↪ D`, let `F` be a finite set of functional dependencies, let the list `l` of schemes
cover `A` and let the distinguished variables `x` and the nondistinguished variables `y` be
pairwise distinct (the map `Sum.elim x (fun p => y p.1 p.2)` is injective). For every terminal
tableau query `q` reached from `jdTableau ⟨l⟩ hl x y` by finitely many chase steps for `F` (and
no join dependencies), the decomposition into `l` is lossless for `F` with values in `D` if and
only if the summary of `q`, the row of distinguished variables, is one of its rows.
