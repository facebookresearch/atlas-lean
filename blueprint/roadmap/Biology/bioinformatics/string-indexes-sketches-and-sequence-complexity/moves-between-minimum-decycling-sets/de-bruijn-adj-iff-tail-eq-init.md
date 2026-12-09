# Arcs as suffix–prefix overlaps

For words `x y : Fin (k + 1) → Fin σ`, there is an arc
`DeBruijnAdj x y` if and only if the suffix `Fin.tail x` of length $k$ of `x` equals the prefix
`Fin.init y` of length $k$ of `y`.

## Sources

- G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 2 (the de Bruijn graph $D_k$).
