# Nearest-selected-exon factor

For a function `f : ℝ → ℝ → ℕ → ℝ`, a natural number `I`, a
real number $\mu$, real numbers $l_i$ and $r_i$ for $i \in \{0, \dots, I - 1\}$, a real number $s$
and a natural number $t$, the number
$g = \sum_i \mu l_i \prod_{j < i} (1 - \mu l_j)\,f(r_i, s, t) + \prod_j (1 - \mu l_j)$.

## Sources

- introduced here, for the factor $g_\ell(r, s, t, \mu)$ of I. Jurić, S. Aeschbacher and G. Coop, *The strength of selection against Neanderthal introgression*, PLoS Genetics 12 (2016) e1006340, Methods ("Model"), Eq (5), which is stated there for the $I_\ell$ exons in a window around a neutral site $\ell$, ordered by distance, with lengths $l_i$ in base pairs and recombination rates $r_i$ to the site, the probability $\mu$ that an exonic base is under purifying selection, and for `f` the autosomal factor of Eq (2) or the X-linked factor of Eq (3).
