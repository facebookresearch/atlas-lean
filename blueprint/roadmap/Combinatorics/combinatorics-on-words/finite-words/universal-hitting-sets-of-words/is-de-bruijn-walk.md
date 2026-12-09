# Walk of the de Bruijn graph

A sequence `v : Fin l → Fin k → α` of `l` vertices is a walk
when `IsDeBruijnArc (v i) (v (i + 1))` for every `i` with `i + 1 < l`. Vertices may repeat.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021) 395–409, Section 2.1.2 (walks of `l` vertices). https://doi.org/10.1089/cmb.2020.0432
