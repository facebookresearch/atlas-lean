# Quasi-stationary weights

For a real number $\alpha$, the vector $u \in \mathbb{R}^N$ with
$u_c = \frac{2^{c-1}}{c!} P_{c-1}(\alpha)$ for the copy numbers $c = 1, \dots, N$; at the index
`k : Fin N` it is $2^k P_k(\alpha) / (k+1)!$. Its first entry is $u_1 = 1$, and
$\frac{2^{c-1}}{c!} = 1 / \prod_{j=2}^{c} J_{j,j-1}$. When $\alpha$ is a root of $P_N$ it is a
left eigenvector of $J$ for $\alpha$ (`weight_vecMul_generator`); at the largest real root all its
entries are positive (`weight_pos`).

## Sources

- S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447 (PMC6150543), Results, Lemma 3 (II) and Theorem 4, <https://doi.org/10.1371/journal.pcbi.1006447>.
