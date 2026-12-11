# The forbidden-word set is a small universal hitting set

Let `α` be a finite alphabet of
size `σ ≥ 2`, `a` a letter and `w` a length with `d = ⌊log_σ (w / ln w)⌋₊ - 1 ≥ 1`
(`forbiddenRunLength σ w`). Then `forbiddenWordSet a d w` meets every walk of `w` vertices of the
de Bruijn graph of order `w`, and its relative size is at most `σ ^ 2 ln w / w + 3 / w`.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021) 395–409, Section 2.2.2, Theorem 2 (the `(O(ln(w)/w), w)`-UHS), and Section 3.2, Lemmas 2 and 6. https://doi.org/10.1089/cmb.2020.0432
