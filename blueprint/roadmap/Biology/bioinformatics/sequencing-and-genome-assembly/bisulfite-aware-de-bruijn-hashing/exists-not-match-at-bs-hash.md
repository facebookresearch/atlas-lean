# The bisulfite hash has false positives

For `0 < m` and every `w`, the word of `m`
letters C does not match the text of `m` letters T at offset `0`, but its bisulfite hash matches
the hash of that text there, so the converse of `matchAt_textHash` fails.

## Sources

- N. Prezza, F. Vezzi, M. Käller and A. Policriti, "Fast, accurate, and lightweight analysis of BS-treated reads with ERNE 2", *BMC Bioinformatics* 17 (Suppl 4) (2016) 69, Methods, "The dB-hash data structure", Lemma 1. https://doi.org/10.1186/s12859-016-0910-3
