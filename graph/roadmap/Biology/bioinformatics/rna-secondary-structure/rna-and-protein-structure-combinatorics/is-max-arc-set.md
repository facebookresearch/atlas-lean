# Maximum-size arc set

For a relation `pair` of allowed base pairs, a finite set `P` of
pairs of positions is a maximum-size arc set of the sequence `s` when it is a secondary structure of
`s` whose pairs join allowed bases (`IsStructure pair 0 s P`: pairs `(i, j)` with `i < j`, no two
sharing a position or crossing, positions numbered from `0`), and no such structure has more pairs
(Jedwab, Petrie and Simon, *Theoret. Comput. Sci.* 833 (2020) 147–163, Definitions 2.1 and 2.2).
