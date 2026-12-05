# Quasi-stationary copy-number law

For a real number $\alpha$, the vector
$v = u / \sum_{c=1}^{N} u_c$, where $u$ is `weight N α`. When $\alpha$ is the largest real root
of $P_N$, its entries are positive and sum to $1$ (`quasiStationary_pos`, `sum_quasiStationary`),
and $v_d$ is the limiting fraction of viable cells with $d$ copies (`tendsto_viableLaw`). It
depends only on $N$ and $\alpha$, not on $p$ or on the founder. If the sum vanishes, every entry
is $0$ by Lean's convention $x / 0 = 0$.

## Sources

- S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447 (PMC6150543), Results, Theorem 4, <https://doi.org/10.1371/journal.pcbi.1006447>.
