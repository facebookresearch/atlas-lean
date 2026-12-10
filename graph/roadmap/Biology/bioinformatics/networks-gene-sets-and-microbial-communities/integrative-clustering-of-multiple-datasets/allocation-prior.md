# MDI conditional prior of the allocations of one gene

Given mixture proportions
$\pi_{ck}$ and association parameters $\varphi_{kl}$, the agreement-coupled law
`agreementLaw π φ` on allocation vectors $(c_1, \dots, c_K) \in \{1, \dots, N\}^K$: the measure
giving each allocation vector the weight
$\prod_k \pi_{c_k k} \prod_{k < l} (1 + \varphi_{kl} \mathbf{1}[c_k = c_l])$ divided by the
sum of these weights over all allocation vectors.

## Sources

- P. Kirk, J. E. Griffin, R. S. Savage, Z. Ghahramani and D. L. Wild, Bayesian correlated clustering to integrate multiple datasets, Bioinformatics 28 (2012) 3290–3297, Section 2.2, Eq. (3).
