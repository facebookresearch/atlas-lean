# Implication of a join dependency by the chase

Over a finite attribute type `A` with
decidable equality, linearly ordered variables `V` and values `D` with decidable equality, with
an embedding `e : V ↪ D`, let `F` be a finite set of functional dependencies and `J` a finite
set of join dependencies, let every join dependency of `J` and the join dependency `j` be over
`A` (`IsOver Finset.univ`), and let the distinguished variables `x` and the nondistinguished
variables `y` be pairwise distinct (the map `Sum.elim x (fun p => y p.1 p.2)` is injective). For
every terminal tableau query `q` reached from `jdTableau j hj x y` by finitely many chase steps
for `F` and `J`, `F` and `J` imply `j` over `A` with values in `D` if and only if the summary of
`q` is one of its rows.
