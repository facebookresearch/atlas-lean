# Set meeting every walk of `l` vertices

A set `A` of `k`-mers meets every walk of `l`
vertices when every walk `v : Fin l → Fin k → α` (`IsDeBruijnWalk v`) has a vertex `v i ∈ A`.
For `l = 0` the empty walk has no vertex, so no set qualifies.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021) 395–409, Section 2.1.2 (hitting every walk of `l` vertices). https://doi.org/10.1089/cmb.2020.0432
