# Wright–Fisher generator identity for normalized monomials

Let $K\ge2$ be an integer and let $\alpha_1,\ldots,\alpha_K$ be positive real numbers with sum $\theta$. On the simplex $\Delta_K=\{x\in[0,1]^K:\sum_{i=1}^K x_i=1\}$, use the Wright–Fisher generator on polynomials in the ambient coordinates given by

$$
(Af)(x)=\frac12\sum_{i,j=1}^K x_i(\delta_{ij}-x_j)\,\partial_i\partial_j f(x)+\frac12\sum_{i=1}^K(\alpha_i-\theta x_i)\,\partial_i f(x),
$$

where $\delta_{ij}$ is $1$ for $i=j$ and $0$ otherwise, and $\partial_i$ differentiates with respect to $x_i$. For $m\in\{0,1,2,\ldots\}^K$, put $|m|=\sum_{i=1}^K m_i$ and

$$
h_m(x)=\frac{\Gamma(\theta+|m|)}{\Gamma(\theta)}\prod_{i=1}^K\frac{\Gamma(\alpha_i)}{\Gamma(\alpha_i+m_i)}x_i^{m_i},
$$

where $\Gamma$ is the gamma function and a zeroth power is $1$ even at zero. If $e_i$ is the $i$th coordinate unit vector, then for every $x\in\Delta_K$,

$$
(Ah_m)(x)=\frac{\theta+|m|-1}{2}\sum_{\substack{1\le i\le K\\m_i>0}}m_i\bigl(h_{m-e_i}(x)-h_m(x)\bigr).
$$

An empty sum is zero.

## Depends on

- [Finite-type Fleming–Viot and Wright–Fisher martingale problems](finite-type-fleming-viot-k-allele-wright-fisher.md)

## Proof depends on

None.

## Sources

- O. Papaspiliopoulos, M. Ruggiero and D. Spanò, "Conjugacy properties of time-evolving Dirichlet and gamma random measures", Electronic Journal of Statistics 10 (2016), 3452–3489, doi:10.1214/16-EJS1194, arXiv:1607.02896v2, Section 4.2, equations (40) and (42) and the generator computation in the proof of Proposition 4.2, preprint p. 29.
