# Walk in a bidirected graph

**Walk in a bidirected graph** (Schmidt and Alanko, *Algorithms Mol. Biol.* 18 (2023), 5,
Preliminaries). A walk is a nonempty list of steps `(e, b)`, each traversing an arc forwards or
backwards (`traverse`), such that for consecutive steps `s` and `t` the incidence `(v, d)` that
`s` enters and the incidence `(v', d')` that `t` leaves have `v = v'` and `d = -d'`: the walk
leaves each node it passes through with the opposite sign to the one it entered by (`⊙` is its
own opposite). It starts at the node of the incidence its first step leaves and ends at the node
of the incidence its last step enters.
