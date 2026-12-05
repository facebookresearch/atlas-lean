# Generator of the K-allele Wright–Fisher diffusion with mutation and genic selection

Let $K \ge 2$, let $Q = (q_{ij})_{i,j=1}^K$ be a rate matrix, with $q_{ij} \ge 0$ for $i \ne j$ and $\sum_{j=1}^K q_{ij} = 0$ for every $i$, and let $\sigma_1, \ldots, \sigma_K$ be real genic selection coefficients; for $i \ne j$, $q_{ij}$ is the scaled rate at which a gene of type $i$ mutates to type $j$. Let $\Delta_{K-1} = \{x \in [0, 1]^K : \sum_{i=1}^K x_i = 1\}$. The $K$-allele Wright–Fisher generator with mutation matrix $Q$ and genic selection $\sigma$ is the operator $L$ on the restrictions to $\Delta_{K-1}$ of the twice continuously differentiable functions $f$ on $\mathbb R^K$, the partial derivatives of such a restriction being the restrictions of those of $f$, given by

$$Lf(x) = \frac12\sum_{i,j=1}^K x_i(\delta_{ij} - x_j)\,\partial_i\partial_jf(x) + \sum_{i=1}^K b_i(x)\,\partial_if(x), \qquad b_i(x) = \sum_{j=1}^K x_jq_{ji} + x_i\Bigl(\sigma_i - \sum_{j=1}^K\sigma_jx_j\Bigr),$$

for $x \in \Delta_{K-1}$.

## Remarks

Durrett derives these coefficients for the $K$-allele Moran model with $2N$ genes, in which type $i$ has fitness $1 - s_i$ and mutates to type $j$ at rate $\mu_{ij}$, run at rate $N$: with $\beta_{ij} = N\mu_{ij}$, $\beta_{i\cdot} = \sum_j\beta_{ij}$ ($\mu_{ii} = 0$) and $\gamma_i = Ns_i$, the drift is $-x_i\beta_{i\cdot} + \sum_jx_j\beta_{ji} + x_i\sum_jx_j(\gamma_j - \gamma_i)$ and the covariance is $x_i(\delta_{ij} - x_j)$. The Wright–Fisher model with $2N$ genes gives the same limit with $\beta_{ij} = 2N\mu_{ij}$ and $\gamma_i = 2Ns_i$ (p. 315); in his two-allele Examples 7.4 and 7.5, $\mu$ is a mutation probability per generation and time is in units of $2N$ generations. In the notation here, $q_{ij} = \beta_{ij}$ for $i \ne j$, $q_{ii} = -\beta_{i\cdot}$ and $\sigma_i = -\gamma_i$. In his proof of the stationary law under selection he subtracts $\gamma_K$ from every $\gamma_j$, noting that this does not change the generator, because $\sum_ix_i = 1$.

Barbour, Ethier and Griffiths write the generator with a general infinitesimal matrix $(\gamma_{ij})$ for mutation and a real symmetric matrix $(\sigma_{ij})$ for diploid selection, with drift $\sum_j\gamma_{ji}x_j + x_i\bigl(\sum_j\sigma_{ij}x_j - \sum_{k,l}\sigma_{kl}x_kx_l\bigr)$; the domain above is theirs, and they attribute this formulation to Sato (1978). [Parent-independent mutation](k-allele-generator-with-parent-independent-mutation.md) is the case $q_{ij} = \frac\theta2\nu_j$ for $i \ne j$.

## Expansion

Derived here; no cited source states the following.

- With the values of $q_{ij}$ and $\sigma_i$ given in the remarks, Durrett's drift is $b_i$ on $\Delta_{K-1}$, since $\sum_jx_j = 1$ there.
- The display uses only the derivatives of $f$ of order at most two at points of $\Delta_{K-1}$, so it also defines $Lf$ for $f$ twice continuously differentiable on a neighborhood of $\Delta_{K-1}$: multiplying such an $f$ by a smooth function equal to $1$ near $\Delta_{K-1}$ and supported in that neighborhood gives a twice continuously differentiable function on $\mathbb R^K$ with the same derivatives on $\Delta_{K-1}$.
- With $\gamma = Q$ and the additive matrix $\sigma_{ij} = \sigma_i + \sigma_j$, the selection term of Barbour, Ethier and Griffiths is $x_i(\sigma_i - \sum_j\sigma_jx_j)$ on the simplex.
- For $K = 2$ and $f(x) = g(x_1)$, $Lf(x) = \frac12x_1(1 - x_1)g''(x_1) + \bigl((\sigma_1 - \sigma_2)x_1(1 - x_1) + q_{21}(1 - x_1) - q_{12}x_1\bigr)g'(x_1)$, which is the [two-allele generator](selection-mutation-generator.md) at $x_1$ with $\alpha = \sigma_1 - \sigma_2$, $\theta_1 = 2q_{21}$ and $\theta_2 = 2q_{12}$, and Durrett's two-allele Wright–Fisher generator (7.3) with $\gamma = \sigma_1 - \sigma_2$, $\beta_1 = q_{21}$ and $\beta_2 = q_{12}$.
- With one locus of $K$ alleles and no interactions ($L = 1$, $M_1 = K$, $J = 0$), the generator of the [coupled Wright–Fisher diffusion with pairwise selection](../coupled-wright-fisher-diffusion-duality/coupled-wright-fisher-diffusion-with-pairwise-selection.md) is this one with $q_{ij} = u_{ij}$ for $i \ne j$ and $\sigma = h$. Its requirement $h \ge 0$ excludes no generator, since adding the same constant to every $\sigma_i$ leaves the generator unchanged on the simplex (Durrett, p. 321).

## Sources

- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>: Section 8.1, pp. 313–315 (the $K$-allele Moran model, its drift and covariance, and the Wright–Fisher scaling); proof of Theorem 8.5, p. 321 (the shift of the $\gamma_j$); Examples 7.4 and 7.5, pp. 252–254 (time in units of $2N$ generations, and the two-allele generator (7.3)). Read in the copy of the second edition on R. Durrett's web page, whose chapter and page numbers match the published edition.
- A. D. Barbour, S. N. Ethier and R. C. Griffiths, "A transition function expansion for a diffusion model with selection", *Annals of Applied Probability* 10 (2000), 123–162, <https://doi.org/10.1214/aoap/1019737667>: Section 1, (1.1) and (1.2), and the domain of the generator and the convention for the derivatives of restrictions stated after (1.2).
