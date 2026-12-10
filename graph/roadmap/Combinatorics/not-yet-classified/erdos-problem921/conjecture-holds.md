# Conjecture holds

Resolved true: Holds. erdosproblems.com/921 records that Kierstead-Szemeredi-Trotter (1984)
proved f_k(n) is Theta(n^{1/(k-2)}) for all k>=4. The encoding gives both bounds as eventual
statements with constants: some k-chromatic n-vertex graph with all odd cycles longer than c1
n^{1/(k-2)}, and every k-chromatic n-vertex graph has an odd cycle of length <= c2 n^{1/(k-2)}.
That is equivalent to f_k(n) asymp n^{1/(k-2)} up to constants (chi=k>=4 forces an odd cycle).
Identical to upstream, which links a Lean proof. This records external mathematics; no external
Lean proof was replayed or imported by this migration. Source: Erdos Problems #921,
https://www.erdosproblems.com/921; H. A. Kierstead, E. Szemeredi, W. T. Trotter, On coloring
graphs with locally small chromatic number, Combinatorica 4 (1984) 183-185,
https://www.erdosproblems.com/latex/921; formal-conjectures erdos_921,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/921.lean.
Moved from `OpenConjectures/Combinatorics/ErdosProblem921`.
