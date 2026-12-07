# Run length of the forbidden-word set

For an alphabet size `σ` and a word length `w`, it is
`⌊log_σ (w / ln w)⌋₊ - 1` with natural subtraction. For `w ≤ 1`, Lean's conventions
`Real.log 0 = Real.log 1 = 0`, `x / 0 = 0` and `Real.logb σ 0 = 0` give `0`.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021) 395–409, Section 3.2.1, Definition 2 (`d = ⌊log_σ(w / ln(w))⌋ - 1`). https://doi.org/10.1089/cmb.2020.0432
