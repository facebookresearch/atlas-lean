# Arguments read by backtracking

Backtracking from the root reads $M_m$ at
$\sigma_m = \emptyset$ (for $j \ge m$ the argument is $\emptyset$), and, at each site
$j < m$, takes the stored choice $(b, U)$ for $\sigma_{j+1}$ and reads $M_j$ at
$\sigma_j = (\sigma_{j+1} \cup U) \cap R_{j-1}$.
