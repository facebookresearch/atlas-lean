# Contexts selecting a new position

For a selection scheme `f : (Fin w → α) → Fin w`, a
context is a string `c` of `2 w - 1` letters, whose windows `c[i, w]` (`kmerAt c i _`) start at
`i = 0, …, w - 1`. The context selects a new position when
`f (c[w - 1, w]) + (w - 1) ≠ f (c[i, w]) + i` for every `i < w - 1`.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021) 395–409, Section 3.1.1, Definition 1 (`S_f`). https://doi.org/10.1089/cmb.2020.0432
