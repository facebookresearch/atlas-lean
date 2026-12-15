# Forbidden-word set

For a letter `a` and lengths `d` and `w`, it is the set of words
`x : Fin w → α` that start with `a ^ d` (`HasRunAt a d x 0`) or do not contain `a ^ d`
(`¬ ContainsRun a d x`). The source takes `a = 0` and `d = ⌊log_σ (w / ln w)⌋ - 1`.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021) 395–409, Section 3.2.1, Definition 2 (Forbidden Word UHS). https://doi.org/10.1089/cmb.2020.0432
