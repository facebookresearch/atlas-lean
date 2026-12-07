# Class-wise genomic control of one study

A study reports effect estimates `β̂_j` with
variances `V_j`, hence statistics `T_j = β̂_j² / V_j`, at the markers `j` of a finite set `S`,
each marker in a class `K j` (directly genotyped or imputed, in GWAMA). The inflation factor of
class `c` is the median ratio `λ̂_c = median(T_j : j ∈ S, K j = c) / m₁` of the statistics of
the markers of `S` in class `c` only, with the midpoint median and `m₁ = (Φ⁻¹(3/4))²`, and each
variance is inflated by the factor of its own class: `V_j^GC = λ̂_{K j} · V_j`. For every class
`c` with `λ̂_c ≠ 0`, the corrected statistics `β̂_j² / V_j^GC` of the markers of class `c` have
midpoint median `m₁`, so their median ratio is `1`.
