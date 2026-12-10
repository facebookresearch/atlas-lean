# Refining a contact matrix never decreases R0

This page compares the basic reproduction number of an SEIR model whose contact matrix is stratified by age alone with that of the same model when contacts are further stratified by one or more extra attributes, such as socioeconomic status.

Contacts are stratified by $K$ age groups $i, j = 1, \dots, K$, and in the refinement also by $V_1$ classes $\alpha, \beta = 1, \dots, V_1$ of one more attribute. A subgroup is a pair $i\alpha$, and matrices over subgroups are flattened to size $K V_1 \times K V_1$ with rows and columns indexed by $i\alpha$. For the age-only description, $N$ is the diagonal matrix of age-group sizes, $N_{ij}$ its entries, $R$ the symmetric matrix of total contacts between age groups and $\tilde C = R N^{-1}$. For the refinement, $N_G$ is the diagonal matrix of subgroup sizes, $R_G$ the symmetric matrix of total contacts between subgroups, with entries $(R_G)_{i\alpha, j\beta}$, and $\tilde G = R_G N_G^{-1}$. $\rho(M)$ is the spectral radius of a matrix $M$, the largest modulus of its eigenvalues. For an SEIR model with transmissibility $\Phi$ and recovery rate $\Gamma$, the basic reproduction number is $\mathcal R_0 = (\Phi/\Gamma)\rho(\tilde G)$, respectively $(\Phi/\Gamma)\rho(\tilde C)$, as in [R0 of SEIR with a generalized contact matrix](r0-of-seir-with-a-generalized-contact-matrix.md).

**Theorem.** Let $\tilde C = R N^{-1} \in \mathbb R^{K \times K}$ with $R$ symmetric nonnegative and $N$ positive diagonal, and let $\tilde G = R_G N_G^{-1} \in \mathbb R^{K V_1 \times K V_1}$ with $R_G$ symmetric nonnegative and $N_G$ positive diagonal be a refinement by one more attribute, i.e.
$$
\sum_{\alpha, \beta = 1}^{V_1} (R_G)_{i\alpha, j\beta} = R_{ij}, \qquad \sum_{\alpha, \beta = 1}^{V_1} (N_G)_{i\alpha, j\beta} = N_{ij}.
$$
Then $\rho(\tilde G) \ge \rho(\tilde C)$. Iterating, adding attributes never decreases $\mathcal R_0$.

## Depends on

- [R0 of SEIR with a generalized contact matrix](r0-of-seir-with-a-generalized-contact-matrix.md)

## Proof depends on

None.

## Expansion

$\tilde C = R N^{-1}$ is similar to the symmetric matrix $N^{-1/2} R N^{-1/2}$, so it has real spectrum, and by Perron–Frobenius its spectral radius is its largest eigenvalue. By the Rayleigh principle,

$$\rho(\tilde C) = \max_{x \ne 0} \frac{x^{\mathsf T} R\, x}{x^{\mathsf T} N x}, \qquad \rho(\tilde G) = \max_{y \ne 0} \frac{y^{\mathsf T} R_G\, y}{y^{\mathsf T} N_G\, y}.$$

Lifting any $x \in \mathbb R^K$ to $y_{i\alpha} = x_i$ gives $y^{\mathsf T} R_G y = \sum_{i,j} x_i x_j \sum_{\alpha,\beta} (R_G)_{i\alpha, j\beta} = x^{\mathsf T} R x$ and $y^{\mathsf T} N_G y = x^{\mathsf T} N x$. So every quotient available for $\tilde C$ is also available for $\tilde G$, and the maximum can only grow. Aggregating contacts over an attribute therefore never overestimates $\mathcal R_0$, so it never underestimates the critical transmissibility. In survey data stratified by age and socioeconomic status, the generalized matrices changed both $\mathcal R_0$ and how the attack rate was distributed across socioeconomic groups.

## Sources

- A. Manna, L. Dall'Amico, M. Tizzoni, M. Karsai, N. Perra, "Generalized contact matrices allow integrating socioeconomic variables into epidemic models", *Science Advances* (2024), Theorem 1 (Spectral radius of generalized contact matrices), <https://doi.org/10.1126/sciadv.adk4606> (PMC11468902).
