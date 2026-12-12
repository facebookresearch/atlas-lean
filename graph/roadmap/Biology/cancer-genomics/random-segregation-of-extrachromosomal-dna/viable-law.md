# Copy-number law among viable cells

For a founder with copy number $c$ (the index `i`) and
$g$ generations, the vector $d \mapsto (M^g)_{cd} / s_g(c)$ with
$s_g(c) = \sum_{e=1}^{N} (M^g)_{ce}$: the row of $M^g$ divided by its sum, which is the
fraction of viable cells with $d$ copies (the index `j`). If $s_g(c) = 0$, the value is $0$ by
Lean's convention $x / 0 = 0$.

## Sources

- S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447 (PMC6150543), Results, "Mathematical analysis of the basic model" (the $i$th row of $M^g$ divided by $s_g(i)$), <https://doi.org/10.1371/journal.pcbi.1006447>.
