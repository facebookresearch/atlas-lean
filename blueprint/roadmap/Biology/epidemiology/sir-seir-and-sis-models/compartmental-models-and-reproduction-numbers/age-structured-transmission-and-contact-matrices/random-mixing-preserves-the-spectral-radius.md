# Random mixing preserves the spectral radius

This page asks under which mixing pattern across an added attribute, such as socioeconomic status, the refinement of an age-stratified contact matrix has the same spectral radius as the matrix it refines.

Contacts are stratified by $K$ age groups $i, j = 1, \dots, K$, and in the refinement also by $V_1$ classes $\alpha, \beta = 1, \dots, V_1$ of one more attribute; a subgroup is a pair $i\alpha$. $N$ is the positive diagonal matrix of age-group sizes, $R$ the symmetric nonnegative matrix of total contacts between age groups and $\tilde C = R N^{-1}$. $N_G$ is the positive diagonal matrix of subgroup sizes, $R_G$ the symmetric nonnegative matrix of total contacts between subgroups, with entries $(R_G)_{i\alpha, j\beta}$, and $\tilde G = R_G N_G^{-1}$. $\tilde G$ is a refinement of $\tilde C$ by one more attribute: $\sum_{\alpha, \beta} (R_G)_{i\alpha, j\beta} = R_{ij}$ and $\sum_{\alpha, \beta} (N_G)_{i\alpha, j\beta} = N_{ij}$. $\rho(M)$ is the spectral radius of a matrix $M$, the largest modulus of its eigenvalues. Mixing across the added attribute is random when, for each pair of age groups $i, j$, the contacts between subgroups $i\alpha$ and $j\beta$ are proportional to the product of the subgroup sizes $(N_G)_{i\alpha, i\alpha}$ and $(N_G)_{j\beta, j\beta}$.

**Theorem.** Let $\tilde G$ be a refinement of $\tilde C$ by one more attribute as above, so that $\rho(\tilde G) \ge \rho(\tilde C)$ by [Refining a contact matrix never decreases R0](refining-a-contact-matrix-never-decreases-r0.md). Equality holds under random mixing across the added attribute, i.e. when contacts are proportional to the product of subgroup sizes: then $\rho(\tilde G) = \rho(\tilde C)$.

## Depends on

- [Refining a contact matrix never decreases R0](refining-a-contact-matrix-never-decreases-r0.md)

## Proof depends on

- [Refining a contact matrix never decreases R0](refining-a-contact-matrix-never-decreases-r0.md)

## Expansion

The gap between $\rho(\tilde G)$ and $\rho(\tilde C)$ can be strict when mixing across the added attribute is not random.

## Sources

- A. Manna, L. Dall'Amico, M. Tizzoni, M. Karsai, N. Perra, "Generalized contact matrices allow integrating socioeconomic variables into epidemic models", *Science Advances* (2024), random-mixing corollary of Theorem 1, Results, section "Spectral properties of generalized contact matrices and the basic reproductive number", <https://doi.org/10.1126/sciadv.adk4606> (PMC11468902).
