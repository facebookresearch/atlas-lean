# Tableau query of a join dependency

Let `j` be a join dependency over the finite input
attribute type `A` (`j.IsOver Finset.univ`: every attribute lies in some scheme), and let
`x : A → V` and `y : Fin j.schemes.length → A → V` be supplied labels. The tableau has, for each
position `i` of the scheme list of `j` with scheme `X`, the free tuple whose entry at `b` is
`x b` if `b ∈ X` and `y i b` otherwise; the summary is `x`, so the output index type is `A`. The
rows form the usual fresh tableau of `j`, with distinguished variables `x` and pairwise distinct
nondistinguished variables `y`, when the combined labelling `Sum.elim x (fun p => y p.1 p.2)` is
injective. The constructor does not require this, and the implication theorems below assume it
as `hxy`; without it the rows can collapse, and with `y i b = x b` every row is the summary. The
signature carries `[DecidableEq A]` and `[DecidableEq V]`.
