# Left Contexts

For a finite text `y` over an alphabet with decidable equality, the left contexts of a
pattern `s` are the symbols at positions `k < |y|` for which `s` starts at `k+1`. For empty `s`
the final symbol is included; there is no predecessor for an occurrence at position zero.
