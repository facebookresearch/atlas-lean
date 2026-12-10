# Characterization of safe sequences

Let `G` be an `s`-`t` DAG and `X` a list of nodes.
The following are equivalent: `X` is safe for path covers; some node `u` has every `s`-`t`
path through `u` containing `X` as a sublist; `X` is a sublist of the extension of some node
`v`: the sequence of `s`-`v` cutnodes followed by the sequence of `v`-`t` cutnodes without
its first entry, which repeats `v`, so that `v` is kept once.

## Sources

- F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for Path-Covering Problems*, ESA 2025; arXiv:2411.03871v4, Section 1.1, Theorem 1 (proof in Section 3.1).
