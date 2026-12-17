# Likelihood of variant proportions in pooled viral sequencing

**Likelihood of variant proportions in pooled viral sequencing** (Valieris et al. 2021,
Section 2). For an `s × v` signature matrix `P`, alternate and reference read counts `ca i` and
`cr i` at each site `i` and proportions `w`,
`L(w) = ∏ i, ∑ za, ∑ zr, M(za, zr) * ∏ j, (P i j * w j) ^ za j * ((1 - P i j) * w j) ^ zr j`,
where `za` and `zr : Fin v → ℕ` run over the latent counts of the alternate and reference reads
from each variant with `∑ j, za j = ca i` and `∑ j, zr j = cr i`, and
`M(za, zr) = (ca i + cr i)! / ((∏ j, (za j)!) * ∏ j, (zr j)!)` is the multinomial coefficient of
the `2 * v` cells (`Nat.multinomial` over `Fin v ⊕ Fin v`).
