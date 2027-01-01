# Chiappori-Ekeland characterization of group demand

For a group of K members that always reaches efficient outcomes, the pseudo-Slutsky matrix is a symmetric negative semidefinite matrix plus a matrix of rank at most K-1. Locally this property also characterizes group demand, if the first matrix is degenerate in the direction of prices only and the vectors of the decomposition are linearly independent.

**Setting.** Fix $K\ge2$ members and $n$ goods. Members have $C^2$ strictly concave utilities on an open convex set of group bundles, possibly with externalities. For Pareto weights $\mu$ in the open simplex, $\xi(p,m,\mu)$ maximizes $\sum_k\mu_ku^k$ on the budget set, and group demand is $x(p,m)=\xi(p,m,\mu(p,m))$ for a $C^1$ weight map $\mu$. Its pseudo-Slutsky matrix is $S=D_px+(D_mx)\,x^{\top}$. The demand satisfies SR($K-1$) at $(p,m)$ if

$$
S(p,m)=\Sigma(p,m)+R(p,m),\qquad\Sigma=\Sigma^{\top}\preceq0,\quad\operatorname{rank}R\le K-1 .
$$

**Theorem (Chiappori and Ekeland 2006).**

1. Every such group demand with $C^1$ fixed-weight demand $\xi$ satisfies SR($K-1$) at every $(p,m)$.
2. Conversely, write $q=p/m$ and let $d(q)$ be a $C^\infty$, strictly positive normalized demand with $q\cdot d(q)=1$. Near $q^0$, assume $Dd(q)(I-qd(q)^\top)=\Sigma(q)+\sum_{s=1}^{K-1}a_s(q)b_s(q)^\top$, where $\Sigma(q)$ is symmetric and negative semidefinite with kernel spanned by $q$, and the $2K-1$ vectors $d(q),a_1(q),b_1(q),\ldots,a_{K-1}(q),b_{K-1}(q)$ are linearly independent. Then there is a local collective rationalization with $K$ members and private goods only: near $q^0$ there are shares $w_k(q)$ with $\sum_kw_k(q)=1$ and, near the consumption $y_k(q^0)$ of each member, strictly increasing and strictly concave utilities $u^k$, such that $d(q)=\sum_ky_k(q)$ and $y_k(q)$ maximizes $u^k$ subject to $q\cdot y\le w_k(q)$.

For $K=2$ part 1 is the Browning-Chiappori decomposition.

## Depends on

- [Browning-Chiappori collective Slutsky decomposition](browning-chiappori-pseudo-slutsky.md)
- [Utility-maximizing (Marshallian) demand](../../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)

## Proof depends on

- [Utility-maximizing (Marshallian) demand](../../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)

## Expansion

- Necessity: as for two members, the chain rule writes $S$ as the symmetric negative semidefinite Slutsky matrix of fixed-weight demand plus $\sum_{k=1}^{K-1}(\partial\xi/\partial\mu_k)\,b_k^{\top}$.
- Sufficiency: recast the existence of utilities and weights as an exterior differential system on price-income space. For the one-form $\omega=\sum_id_i(q)\,dq_i$ the decomposition with symmetric $\Sigma$ says that $d\omega=\sum_{s<K}\alpha_s\wedge\beta_s+\omega\wedge\gamma$ for suitable one-forms $\alpha_s,\beta_s,\gamma$.
- By the convex Darboux theorem of Ekeland and Nirenberg (for real-analytic demand, by the Cartan-Kähler theorem) there are positive functions $\lambda_k$ and strongly convex functions $V^k$ near $q^0$ with $d=-\sum_k\lambda_k\nabla V^k$. The condition on the kernel of $\Sigma$ gives the convexity.
- Solve $w_k=q\cdot\nabla w_k-\lambda_k\,q\cdot\nabla V^k$ for shares with sum $1$, a linear first-order equation along the rays through the origin. Put $y_k=\nabla w_k-\lambda_k\nabla V^k$ and $u^k(y)=\min\{V^k(q):q\cdot y\le w_k(q)\}$, the minimum over $q$ near $q^0$.
- Check that the constructed utilities are strictly concave near the base point and generate the given demand.

## Remarks

In part 2 the condition on the kernel of $\Sigma$ cannot simply be dropped: for smooth, interior rationalizations with private goods, negative semidefiniteness together with linear independence of the vectors is not enough. For $K=2$ and $n=4$ write $q=p/m$, $t=q_1/q_2$ and $u=(1,t,1,1)$, and let $d(q)=u/(q\cdot u)$. Then, at $m=1$, $S(q,1)=ab^{\top}$ with $b=\nabla_qt$ and $a=(e_2-q_2d)/(q\cdot u)$, so SR(1) holds with $\Sigma=0$, and $d,a,b$ are linearly independent. But there is no rationalization by two members in which the private bundles $y_1(q),y_2(q)$ are interior and continuous in $q$ and the utilities are differentiable, strictly increasing and strictly concave. The prices with a given total $d(q)$ are those with given $t$ and $q\cdot u$, an open piece of a plane. Suppose two of them give the first member the same utility. By efficiency they give the second member the same utility too, and strict concavity at the midpoint of the two splits of the total forces the splits to coincide. The gradient of the first member's utility at $y_1$ is a positive multiple of $q$, and $q\cdot d(q)=1$ fixes the multiple, so the two prices are equal. The first member's utility would thus be a continuous injective function on an open piece of a plane, which is impossible.

## Sources

- [Chiappori and Ekeland (2006), The micro economics of group behavior: general characterization, Journal of Economic Theory 130](https://doi.org/10.1016/j.jet.2005.01.007): Proposition 3 for part 1, Propositions 5, 10 and 11 and Appendix A.1 for part 2.
