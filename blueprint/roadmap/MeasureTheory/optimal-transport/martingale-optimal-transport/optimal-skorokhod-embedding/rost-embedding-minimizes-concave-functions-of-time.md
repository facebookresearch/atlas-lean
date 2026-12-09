# Rost's embedding minimizes strictly concave functions of the stopping time

In the setting of the [optimal Skorokhod embedding problem](optimal-skorokhod-embedding-problem.md), suppose $\mu(\{0\}) = 0$, let $h : \mathbb R_+ \to \mathbb R_+$ be strictly concave and $\gamma(f, t) = h(t)$, and suppose the problem is well posed. Then a minimizer exists, and for every minimizer $\hat\tau$ there is an inverse barrier $R$ with $\hat\tau = \inf\{t \ge 0 : (t, B_t) \in R\}$ almost surely. In particular (SEP) has a solution that is the hitting time of an inverse barrier.

## Depends on

- [The optimal Skorokhod embedding problem](optimal-skorokhod-embedding-problem.md)

## Proof depends on

- [Existence of optimal Skorokhod embeddings](existence-of-optimal-skorokhod-embeddings.md)
- [Monotonicity principle for optimal Skorokhod embeddings](monotonicity-principle-for-optimal-skorokhod-embedding.md)

## Proof route

As for Root's embedding, a minimizer exists and is supported by a $\gamma$-monotone set $\Gamma$; by concavity of $h$ the stop-go pairs are now the pairs with $f(s) = g(t)$ and $s < t$. After removing the paths ending at $0$, which carry no mass because $\mu(\{0\}) = 0$, the inverse barriers $R^{op}$ and $R^{cl}$ built from $\Gamma$ have hitting times $\tau^{cl} \le \hat\tau \le \tau^{op}$ almost surely, and a probabilistic argument with the boundary functions of $R^{cl}$ shows $\tau^{cl} = \tau^{op}$ almost surely.

## Sources

- M. Beiglböck, A. M. G. Cox and M. Huesmann, "Optimal transport and Skorokhod embedding", *Inventiones Mathematicae* 208(2):327–400, 2017, <https://doi.org/10.1007/s00222-016-0692-2>, read from the published open-access version: Section 2, Theorem 2.4 and its proof.
