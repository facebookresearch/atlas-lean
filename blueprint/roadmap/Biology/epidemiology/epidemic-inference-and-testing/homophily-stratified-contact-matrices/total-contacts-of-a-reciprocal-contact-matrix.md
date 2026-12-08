# Total contacts of a reciprocal contact matrix

This page concerns a population split into groups whose contact matrix is reciprocal. It asks how the total number of contacts in the whole population follows from the contact matrix and the group sizes.

**Setting.** A population is stratified over a combined attribute space $A$ (for example age groups), with group sizes $N_i$, and $C_{ij}\ge0$ is the mean number of contacts an individual of group $i$ has with group $j$. $C$ is **reciprocal** if $N_iC_{ij}=N_jC_{ji}$ for all $i,j$, so contacts counted from both sides agree.

**Theorem.** For a reciprocal $C$ the total number of contacts in the population is $\tfrac12\sum_{i,j}N_iC_{ij}$.

## Sources

- C. Kadelka, "Projecting social contact matrices to populations stratified by binary attributes with known homophily", *Mathematical Biosciences and Engineering* 20(2) (2022), 3282–3300, Corollary 2.2 (Section 2), <https://doi.org/10.3934/mbe.2023154> (preprint arXiv:2207.12328).
