# (11.2)

**(11.2)** `list_eq_map_lookup1`: the list of a Braun tree is the list of
its `1, …, |t|` lookups. The book/Isabelle `lookup1` returns `'a` (total,
arbitrary outside range); Lean's returns `Option α` (`none` outside range),
so the Lean statement maps `some` on the right-hand side. Proved from
(11.1) (`lookup1_list`) and `lookup1_eq_none` by extensionality.
