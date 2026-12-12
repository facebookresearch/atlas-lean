# Extension of a node

The concatenation of the sequence of `s`-`v` cutnodes with the
sequence of `v`-`t` cutnodes, where the first entry of the second sequence is dropped:
`cutnodeSeq G s v ++ (cutnodeSeq G v t).tail`.

## Sources

- F. Sena, R. Rizzi and A. I. Tomescu, *Safe Sequences via Dominators in DAGs for Path-Covering Problems*, ESA 2025; arXiv:2411.03871v4, Section 3.1 (extension) and Section 2 (concatenation).
