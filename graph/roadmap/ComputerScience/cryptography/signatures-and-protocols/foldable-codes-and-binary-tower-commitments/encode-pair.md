# Encoding the two halves

Split a message at level `i+1` into its contiguous halves
and let `u` and `v` be their encodings by `Gᵢ`. For each `j < nᵢ`, the entries of the new
encoding at `j` and `j+nᵢ` are `uⱼ+vⱼtᵢⱼ` and `uⱼ+vⱼtᵢ'ⱼ`, respectively.
