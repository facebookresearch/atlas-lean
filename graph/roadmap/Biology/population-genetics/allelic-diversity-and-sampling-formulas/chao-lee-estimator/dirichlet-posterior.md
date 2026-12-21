# The Dirichlet posterior behind the add-λ estimates and its moments

Let $T = K + 1$
species have counts $m_1, \dots, m_T$ in a sample, with $n = \sum_i m_i$ and $q = \sum_i m_i^2$, and
let $\lambda > 0$. Let the prior on the species proportions be the symmetric Dirichlet distribution
$\mathrm{Dir}(\lambda, \dots, \lambda)$, a probability measure on $\mathbb R^T$ concentrated on the
proportions $p_i > 0$ with $\sum_i p_i = 1$, whose density is proportional to
$\prod_i p_i^{\lambda - 1}$ there. Let the posterior be the prior weighted by the likelihood
$\prod_i \max(p_i, 0)^{m_i}$ of the counts and normalized to total mass $1$. Then the posterior is
the Dirichlet distribution with parameters $m_i + \lambda$, and under it, for all species $i$,
$j \ne i$ and $k$,

$$\mathbb E(p_i) = \frac{m_i + \lambda}{T\lambda + n}, \qquad
  \mathbb E(p_i p_j) = \frac{(m_i + \lambda)(m_j + \lambda)}{(T\lambda + n + 1)(T\lambda + n)},
  \qquad
  \mathbb E(p_k^2) = \frac{(m_k + \lambda + 1)(m_k + \lambda)}{(T\lambda + n + 1)(T\lambda + n)},$$

and

$$\sum_{k=1}^T \mathbb E(p_k^2)
  = \frac{q + n(2\lambda + 1) + T(\lambda^2 + \lambda)}{(T\lambda + n + 1)(T\lambda + n)}.$$

The posterior means are the add-$\lambda$ estimates $(m_i + \lambda)/(T\lambda + n)$, whose
pseudocount $\lambda$ is the parameter of the prior.

## Sources

- L. Cecconi, A. Gandolfi and C. C. A. Sastri, "A new estimator for the number of species in a population", arXiv:0804.1030v1 (2008), Section 4, Eq. (12) (the posterior), and Appendix 1, Theorem 7.1 and Lemmas 7.1–7.3 (the moments and their sum), which are stated there for $\lambda \ge 1$; the statement for every $\lambda > 0$ is derived here.
