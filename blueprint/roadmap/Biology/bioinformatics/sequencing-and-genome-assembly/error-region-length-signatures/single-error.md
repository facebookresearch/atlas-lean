# Single-nucleotide error

`SingleError E t r` says that the read `r` arises from the true
sequence `t` by one error of type `E`:
* `Rep`: `t = u ++ c :: v` and `r = u ++ c' :: v` with `c ≠ c'`;
* `Ins_p`, `p ≥ 1`: `t = u ++ w^{p-1} ++ v` and `r = u ++ w^p ++ v`, where `u` does not end with
  `w` and `v` does not begin with `w`, so that the inserted `w` lies in a run of exactly `p`
  copies of `w` in `r` (no homopolymer for `p = 1`, one of length `p` for `p ≥ 2`);
* `Del_m`: `t = u ++ c^{m+1} ++ v` and `r = u ++ c^m ++ v`, where `u` does not end with `c` and
  `v` does not begin with `c`: one `c` is deleted from a run of exactly `m + 1` copies (an
  isolated `c` for `m = 0`).

Here `w^j` is `List.replicate j w`, the run `h_j(w)` of the source.

## Sources

- P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (4a) (notation `Rep`, `Ins_p`, `Del_m`, `h_i(w)`).
