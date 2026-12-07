# Symmetrization makes a contact matrix reciprocal

This page concerns contact matrices of a population split into groups. It asks how to adjust a contact matrix whose two counts of the same contacts disagree, so that contacts counted from both sides agree.

**Setting.** A population is stratified over a finite combined attribute space $A$ (for example age groups), with group sizes $N_i$ for $i\in A$, and a contact matrix $C$ gives for all $i,j\in A$ a number $C_{ij}\ge0$, the mean number of contacts an individual of group $i$ has with group $j$. $C$ is **reciprocal** if $N_iC_{ij}=N_jC_{ji}$ for all $i,j$, so contacts counted from both sides agree. The transformation below divides by $N_i$, so here every group is non-empty: $N_i>0$ for all $i\in A$.

**Theorem.** Let $N_i>0$ for every $i\in A$. For any contact matrix $C$, the matrix $\tilde C_{ij}=(N_iC_{ij}+N_jC_{ji})/(2N_i)$ is reciprocal, that is, $N_i\tilde C_{ij}=N_j\tilde C_{ji}$ for all $i,j\in A$.

## Expansion

Symmetrizing by averaging the two counts of each contact type enforces reciprocity while keeping total contacts.

## Sources

- C. Kadelka, "Projecting social contact matrices to populations stratified by binary attributes with known homophily", *Mathematical Biosciences and Engineering* 20(2) (2022), 3282–3300, Theorem 2.1 (Section 2), <https://doi.org/10.3934/mbe.2023154> (preprint arXiv:2207.12328).
