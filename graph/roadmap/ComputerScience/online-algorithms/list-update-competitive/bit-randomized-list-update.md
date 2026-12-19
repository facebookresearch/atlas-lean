# Reingold–Westbrook–Sleator: the BIT algorithm is $7/4$-competitive for list update

Reingold, Westbrook and Sleator showed that BIT, which keeps one random bit per list item and moves an accessed item to the front exactly when its flipped bit becomes one, is $7/4$-competitive for list update against an oblivious adversary, below the deterministic lower bound for lists of at least eight items.

**Theorem (Reingold–Westbrook–Sleator, 1994).** In the *list update problem* (full cost model), a list of $\ell \ge 1$ distinct items is maintained; accessing the item at position $i$ costs $i$, after which the accessed item may be moved any distance closer to the front at no cost (free exchanges), and any other swap of two adjacent items costs $1$ (paid exchanges). The algorithm BIT initializes an independent uniformly random bit $b(x)$ for each item $x$; on each access to $x$ it complements $b(x)$ and moves $x$ to the front (by free exchanges) if and only if $b(x) = 1$ afterwards, and it never performs paid exchanges. Against an oblivious adversary, for every finite request sequence $\sigma$,

$$
\mathbb{E}\bigl[\mathrm{cost}_{\mathrm{BIT}}(\sigma)\bigr] \le \tfrac{7}{4}\, \mathrm{OPT}(\sigma) + C_\ell,
$$

where $\mathrm{OPT}(\sigma)$ is the optimal offline cost from the same initial list (with paid exchanges allowed) and $C_\ell$ depends only on $\ell$. Every deterministic online algorithm has competitive ratio at least $2 - \frac{2}{\ell + 1}$ in this model, and $2 - \frac{2}{\ell+1} \gt \frac{7}{4}$ exactly when $\ell \ge 8$.

## Expansion

The analysis uses list factoring: in the partial cost model, where an access to position $i$ costs $i - 1$, the cost of an algorithm with the pairwise property decomposes into contributions of pairs of items, each depending only on the subsequence of requests to the two items; BIT has this property because the relative order of two items depends only on their own bits and accesses. For each pair, the joint state of the two bits and of the relative order evolves as a Markov chain, and a potential function on these states shows that the expected cost of BIT is at most $7/4$ times the optimal cost on the two-item projection; summing over pairs and comparing with an offline lower bound gives the bound in the partial cost model. A bound with ratio $c \ge 1$ in the partial cost model transfers to the full cost model, since for any schedule the full cost equals the partial cost plus the number of requests, so both the online cost and $\mathrm{OPT}$ increase by the same amount.

Key unstated prerequisites needed before this node is ready for formalization:

- The list update problem with free and paid exchanges, in the full and partial cost models, and the relation between them.
- Randomized online algorithms against an oblivious adversary.
- The pairwise (list factoring) property and the reduction of competitive analysis to two-item lists.
- The deterministic lower bound $2 - 2/(\ell+1)$ for list update.

## Depends on

- [List Update Problem](list-update-problem.md)
- [Randomized online strategies against an oblivious adversary](../competitive-analysis/randomized-online-strategies.md)
- [No deterministic online list-update algorithm beats $2 - 2/(\ell + 1)$](../list-update-problem/not-competitive.md)

## Proof depends on

- [List Update Problem](list-update-problem.md)
- [Randomized online strategies against an oblivious adversary](../competitive-analysis/randomized-online-strategies.md)
- [No deterministic online list-update algorithm beats $2 - 2/(\ell + 1)$](../list-update-problem/not-competitive.md)

## Sources

- N. Reingold, J. Westbrook and D. D. Sleator, “Randomized competitive algorithms for the list update problem”, *Algorithmica* 11(1) (1994), 15–32, [doi:10.1007/bf01294261](https://doi.org/10.1007/bf01294261) (main result as stated in the abstract: BIT is $7/4$-competitive against an oblivious adversary).
