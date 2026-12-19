# Chiappori-Ekeland characterization of group demand

For a group of K members that always reaches efficient outcomes, the pseudo-Slutsky matrix is a symmetric negative semidefinite matrix plus a matrix of rank at most K-1; locally and generically this property also characterizes group demand.

**Setting.** Fix $K\ge2$ members and $n$ goods. Members have $C^2$ strictly concave utilities on an open convex set of group bundles, possibly with externalities. For Pareto weights $\mu$ in the open simplex, $\xi(p,m,\mu)$ maximizes $\sum_k\mu_ku^k$ on the budget set, and group demand is $x(p,m)=\xi(p,m,\mu(p,m))$ for a $C^1$ weight map $\mu$. Its pseudo-Slutsky matrix is $S=D_px+(D_mx)\,x^{\top}$. The demand satisfies SR($K-1$) at $(p,m)$ if

$$
S(p,m)=\Sigma(p,m)+R(p,m),\qquad\Sigma=\Sigma^{\top}\preceq0,\quad\operatorname{rank}R\le K-1 .
$$

**Theorem (Chiappori and Ekeland 2006).**

1. Every such group demand with $C^1$ fixed-weight demand $\xi$ satisfies SR($K-1$) at every $(p,m)$.
2. Conversely, write $q=p/m$ and let $d(q)$ be a smooth, strictly positive normalized demand with $q\cdot d(q)=1$. Near $q^0$, assume $Dd(q)(I-qd(q)^\top)=\Sigma(q)+\sum_{s=1}^{K-1}a_s(q)b_s(q)^\top$, where $\Sigma$ is symmetric and negative semidefinite and the $2K-1$ vectors $d(q),a_1(q),b_1(q),\ldots,a_{K-1}(q),b_{K-1}(q)$ are linearly independent. Then there is a local collective rationalization with $K$ members, including a private-goods rationalization under the sharing-rule construction of Chiappori–Ekeland, Propositions 5 and 11.

For $K=2$ part 1 is the Browning-Chiappori decomposition.

## Depends on

- [Browning-Chiappori collective Slutsky decomposition](browning-chiappori-pseudo-slutsky.md)
- [Utility-maximizing (Marshallian) demand](../../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)

## Proof depends on

- [Utility-maximizing (Marshallian) demand](../../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)

## Expansion

- Necessity: as for two members, the chain rule writes $S$ as the symmetric negative semidefinite Slutsky matrix of fixed-weight demand plus $\sum_{k=1}^{K-1}(\partial\xi/\partial\mu_k)\,b_k^{\top}$.
- Sufficiency: recast the existence of utilities and weights as an exterior differential system on price-income space.
- Use the SR(K-1) structure and analyticity to apply the Cartan-Kahler theorem and build local utilities.
- Check that the constructed utilities are strictly concave near the base point and generate the given demand.

## Sources

- [Chiappori and Ekeland (2006), The micro economics of group behavior: general characterization, Journal of Economic Theory 130](https://doi.org/10.1016/j.jet.2005.01.007)
