# Expected number of viable cells, one chromosome type

For a founder with copy number $c$
(the index `i`), the number $2^g s_g(c)$ with $s_g(c) = \sum_{d=1}^{N} (M^g)_{cd}$: the expected
number of viable cells after $g$ generations when every viable cell divides each generation and
cells die only when this chromosome type leaves $\{1, \dots, N\}$. The factor $2^g$ is the number
of cells without deaths.

## Sources

- S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447 (PMC6150543), Results, "Mathematical analysis of the basic model", <https://doi.org/10.1371/journal.pcbi.1006447>.
