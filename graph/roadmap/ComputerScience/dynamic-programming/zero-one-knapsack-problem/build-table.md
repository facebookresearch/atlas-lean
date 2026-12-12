# Filling the profit-indexed table

Row $0$ is the base row; row $k + 1$ reads the address
of row $k$, the weight $w_k$ and the profit $p_k$, and fills $P + 1$ cells with `relaxCell`.
