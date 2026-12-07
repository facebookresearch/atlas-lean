# The chase test is sufficient for implication

Over a finite attribute type `A` with
decidable equality, linearly ordered variables and values `D` with decidable equality, let `F`
be a finite set of functional dependencies and `J` a finite set of join dependencies, let every
join dependency of `J` and the join dependency `j` be over `A` (`IsOver Finset.univ`), and let
the distinguished variables `x` and the nondistinguished variables `y` be pairwise distinct (the
map `Sum.elim x (fun p => y p.1 p.2)` is injective). If some tableau query `q` reached from
`jdTableau j hj x y` by finitely many chase steps for `F` and `J` has its summary among its
rows, then `F` and `J` imply `j` over `A` with values in `D`.
