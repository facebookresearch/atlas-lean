# Column probability on a star phylogeny

The probability `P(W_i | w)` of the bases `s j`
at position `i` of `N` aligned sequences that descend independently from a common ancestor with
proximities `q j`, when the ancestral base is drawn from `w i`:
`∑ a, w i a * ∏ j, T_i(s j | a; q j)` (`columnProb_eq` writes it out).

## Sources

- Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and Methods, "Derivation of P(W|w) under the evolutionary model", Eq. (19).
