# Generator of the K-allele Wright–Fisher diffusion with mutation and genic selection

Let $K \ge 2$, let $Q = (q_{ij})_{i,j=1}^K$ be a rate matrix, with $q_{ij} \ge 0$ for $i \ne j$ and $\sum_{j=1}^K q_{ij} = 0$ for every $i$, and let $\sigma_1, \ldots, \sigma_K$ be real genic selection coefficients; for $i \ne j$, $q_{ij}$ is the scaled rate at which a gene of type $i$ mutates to type $j$. Let $\Delta_{K-1} = \{x \in [0, 1]^K : \sum_{i=1}^K x_i = 1\}$. The $K$-allele Wright–Fisher generator with mutation matrix $Q$ and genic selection $\sigma$ is the operator $L$ on the restrictions to $\Delta_{K-1}$ of the twice continuously differentiable functions $f$ on $\mathbb R^K$, the partial derivatives of such a restriction being the restrictions of those of $f$, given by

$$Lf(x) = \frac12\sum_{i,j=1}^K x_i(\delta_{ij} - x_j)\,\partial_i\partial_jf(x) + \sum_{i=1}^K b_i(x)\,\partial_if(x), \qquad b_i(x) = \sum_{j=1}^K x_jq_{ji} + x_i\Bigl(\sigma_i - \sum_{j=1}^K\sigma_jx_j\Bigr),$$

for $x \in \Delta_{K-1}$.

## Sources

- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>: Section 8.1, pp. 313–315 (the $K$-allele Moran model, its drift and covariance, and the Wright–Fisher scaling); proof of Theorem 8.5, p. 321 (the shift of the $\gamma_j$); Examples 7.4 and 7.5, pp. 252–254 (time in units of $2N$ generations, and the two-allele generator (7.3)). Read in the copy of the second edition on R. Durrett's web page, whose chapter and page numbers match the published edition.
- A. D. Barbour, S. N. Ethier and R. C. Griffiths, "A transition function expansion for a diffusion model with selection", *Annals of Applied Probability* 10 (2000), 123–162, <https://doi.org/10.1214/aoap/1019737667>: Section 1, (1.1) and (1.2), and the domain of the generator and the convention for the derivatives of restrictions stated after (1.2).
