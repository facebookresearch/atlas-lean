# Single-subfamily case and bounds of the functional impact score

For an alignment `aln`
of `N` sequences over 21 symbols, labels `sub` partitioning its sequences into subfamilies, and
the substitution `α → β` at position `i` of protein `k`, with `α = aln k i` and `β ≠ α`, let
`n_i` be the symbol counts at position `i` and `N_p` the number of sequences in the subfamily
`sub k`. Then:

* if every sequence is in the subfamily `sub k`, the functional impact score equals the family
  conservation score `ln (n_i(α) / (n_i(β) + 1))`;
* the functional impact score lies between `-(ln N + ln N_p) / 2` and `(ln N + ln N_p) / 2`.

The scores are those of Reva, Antipin and Sander, *Predicting the functional impact of protein
mutations: application to cancer genomics*, Materials and Methods, equations (3), (6) and (7).
