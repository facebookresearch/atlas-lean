# Add/remove neighbours with a null record

Two padded databases `S S' : Fin n → Option U`,
in which `none` is a null record, are add/remove neighbours when they differ in exactly one slot and
that slot holds `none` in one of them: there is a slot `i` with `S i ≠ S' i` and
`S i = none ∨ S' i = none`, and `S j = S' j` for every slot `j ≠ i`.

## Sources

- Thomas Steinke, *Composition of Differential Privacy & Privacy Amplification by Subsampling*, arXiv:2210.00597v4 (2022), §6.2, which simulates the removal or addition of a record by replacing it with a null value ⊥.
