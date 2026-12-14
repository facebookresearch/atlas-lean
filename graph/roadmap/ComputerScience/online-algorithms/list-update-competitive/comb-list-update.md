# Albers–von Stengel–Werchner: the COMB algorithm is $8/5$-competitive for list update

Albers, von Stengel and Werchner showed that COMB, which runs the randomized algorithm BIT with probability $4/5$ and the deterministic TIMESTAMP algorithm with probability $1/5$, is $8/5$-competitive for list update against an oblivious adversary.

**Theorem (Albers–von Stengel–Werchner, 1995).** Consider the list update problem on $\ell \ge 1$ items in the full cost model: accessing the item at position $i$ costs $i$, the accessed item may afterwards be moved closer to the front for free, and every other swap of adjacent items costs $1$. Let BIT be the randomized algorithm of Reingold, Westbrook and Sleator, and let TIMESTAMP be the deterministic algorithm that, on an access to $x$, moves $x$ immediately in front of the first item preceding it in the list that was accessed at most once since the last access to $x$, and leaves $x$ in place if there is no such item or $x$ is accessed for the first time (both use only free exchanges). The randomized algorithm COMB decides once, before the first request and independently of the input, to run BIT with probability $4/5$ and TIMESTAMP with probability $1/5$. Against an oblivious adversary, for every finite request sequence $\sigma$,

$$
\mathbb{E}\bigl[\mathrm{cost}_{\mathrm{COMB}}(\sigma)\bigr] \le \tfrac{8}{5}\, \mathrm{OPT}(\sigma) + C_\ell,
$$

where $\mathrm{OPT}(\sigma)$ is the optimal offline cost from the same initial list (paid exchanges allowed) and $C_\ell$ depends only on $\ell$.

## Expansion

Both BIT and TIMESTAMP have the pairwise property, so in the partial cost model (access to position $i$ costs $i - 1$) their costs decompose over pairs of items and it suffices to analyze request sequences on two items. A two-item sequence is divided into phases according to the pattern of accesses relative to an optimal offline algorithm; for each phase type the expected cost of BIT and the cost of TIMESTAMP are compared with the optimal cost, and the weights $4/5$ and $1/5$ are the mixture for which the worst ratio over the phase types is $8/5$. As for BIT, a ratio $c \ge 1$ in the partial cost model transfers to the full cost model, since every schedule's full cost is its partial cost plus the number of requests.

Key unstated prerequisites needed before this node is ready for formalization:

- The list update problem with free and paid exchanges, the full and partial cost models, and the transfer of ratios $c \ge 1$ between them.
- Randomized online algorithms against an oblivious adversary, and mixtures of online algorithms chosen before the first request.
- The pairwise property of BIT and TIMESTAMP and the phase analysis of two-item request sequences.

## Depends on

- [List Update Problem](list-update-problem.md)
- [Randomized online strategies against an oblivious adversary](../competitive-analysis/randomized-online-strategies.md)
- [Reingold–Westbrook–Sleator: the BIT algorithm is $7/4$-competitive for list update](bit-randomized-list-update.md)

## Proof depends on

- [List Update Problem](list-update-problem.md)
- [Randomized online strategies against an oblivious adversary](../competitive-analysis/randomized-online-strategies.md)
- [Reingold–Westbrook–Sleator: the BIT algorithm is $7/4$-competitive for list update](bit-randomized-list-update.md)

## Sources

- S. Albers, B. von Stengel and R. Werchner, “A combined BIT and TIMESTAMP algorithm for the list update problem”, *Information Processing Letters* 56(3) (1995), 135–139, [doi:10.1016/0020-0190(95)00142-y](https://doi.org/10.1016/0020-0190(95)00142-y) (main result as stated in the abstract: COMB is $8/5$-competitive).
