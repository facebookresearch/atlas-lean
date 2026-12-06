# Single-modality weights

For normalized weights `w` that vanish off modality `m`, the
`w`-weighted affinity from cell `i` to `j` is the `m`-affinity, and the top-`(k + 1)` choices
among the candidates of `i` by that score are exactly the `(k + 1)`-subsets of the candidates
whose members are no farther from `i` in modality `m` than any unselected candidate. Derived
here, not stated in the source.
