# Bidirected graph with self-complemental nodes

**Bidirected graph with self-complemental nodes** (Schmidt and Alanko, *Algorithms Mol.
Biol.* 18 (2023), 5, Preliminaries). A bidirected graph `G = (V, E, c)` has nodes `V`, arcs `E`
and an indicator `c : V → {0, 1}` of self-complemental nodes, here `selfComplemental`. Each arc
`e` is an ordered pair of incidences `fst e` and `snd e`, each a node with a sign in `SignType`
(`1` for `⊕`, `-1` for `⊖`, `0` for `⊙`); parallel arcs and self-loops are allowed. A
self-complemental node admits only incidences `v⊙`, and a normal node only `v⊕` and `v⊖`.
