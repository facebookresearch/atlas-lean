# Anderson-Renault Bertrand-Chamberlin-Diamond

With finitely many firms, sequential search and log-concave match values, the symmetric search equilibrium price does not fall when the search cost rises, as long as some consumers search beyond the first firm; it approaches the full-information price as search becomes free, and approaches the Diamond monopoly price as product diversity vanishes.

**Setting.** $n\ge 2$ firms with constant marginal cost $c$. A consumer's match value at firm $i$ is $\mu\xi_i$ with $\mu>0$ measuring product diversity and $\xi_i$ i.i.d. with a positive log-concave density on a bounded interval. Consumers know the equilibrium price; they learn a firm's actual price and their match there only by visiting it. Firms are visited in uniformly random order; the first visit is free, each further visit costs $s>0$, and returning to a visited firm is free. Consumers have a common finite gross valuation and can leave without buying, for a payoff of zero; the valuation is large enough that the market is covered in equilibrium. The option not to buy is what bounds prices when nobody searches beyond the first firm.

**Theorem (Anderson and Renault 1999).** Take the equilibrium setting of the source, where a symmetric equilibrium with a covered market exists. Let $\underline\xi$ be the least possible match and $\bar s=\mu(\mathbb E\,\xi_i-\underline\xi)$. This is what a consumer with the match $\underline\xi$ expects to gain from one more visit at equal prices. For $s<\bar s$ some consumers search beyond the first firm; for $s>\bar s$ nobody does. For $s\ne\bar s$ there is a unique symmetric equilibrium price $p^*(n,\mu,s)$, and:

- for $s<\bar s$, $p^*$ is nondecreasing in $s$;
- for $s>\bar s$, $p^*$ is the monopoly price, here the highest price at which everybody still buys; so it is at least as high as for every $s<\bar s$;
- as $s\to 0$, $p^*$ converges to the full-information symmetric equilibrium price with $n$ firms;
- as $\mu\to 0$ with $s>0$ fixed, $p^*$ converges to the monopoly price, the Diamond outcome.

At $s=\bar s$ a symmetric equilibrium price with a covered market need not be unique (see the example in the Expansion).

## Depends on

- [Wolinsky monopolistic competition from search](wolinsky-differentiated-search.md)

## Proof depends on

- [Wolinsky monopolistic competition from search](wolinsky-differentiated-search.md)
- [Pandora sequential search problem](pandora-sequential-search-problem.md)

## Expansion

- Consumers use a reservation match $\hat x(\mu,s)$ from the Pandora rule; a deviating firm faces fresh visitors who buy if their match clears the threshold and returning visitors who buy if it beats all others sampled, in both cases only if buying beats leaving without a purchase.
- Derive the deviation demand from every place in the visit order, the search cutoff and the option not to buy. Where some consumers search on, that is $\hat x>\underline\xi$ and $s<\bar s$, and this option does not bind, the first-order condition at $p^*$ determines $p^*$. For $s>\bar s$ a small increase of a price makes nobody visit a second firm, so $p^*$ is a corner, the highest price at which everybody still buys. In both of these cases there is only one candidate for $p^*$.
- At $s=\bar s$ there can be many. Let $n=2$, $\mu=1$, $c=0$, let the common valuation be $3$, the matches uniform on $[0,1]$ and $s=\frac12$. Then every $p\in[1,3]$ is a symmetric equilibrium price, and everybody buys. After a match $x$ one more visit at equal prices is worth $\frac{(1-x)^2}2-\frac12\le0$, so almost everybody buys at the first firm, and a lower price attracts nobody. A firm that charges $p+d$ with $d>0$ keeps exactly the first visitors with a match $x\ge d$, up to ties: the others go to the rival, where they expect $3-p\ge0$ after the cost of the visit. Its profit is $\frac12(p+d)\max(1-d,0)\le\frac p2$, because $p\ge1$.
- Check deviations to every price, not only the first-order condition. A log-concave match density does not make the deviation demand log-concave: for $n=2$, $\mu=1$, $c=0$, a common valuation of $3$, matches $\xi_i$ uniform on $[0,1]$ and $s=\frac18$, so that $\hat x=\frac12$ and $p^*=\frac23$, a firm that charges $p^*+d$ sells $\frac12-\frac34d$ for $0\le d\le\frac12$ and $\frac12(1-d)^2$ for $\frac12\le d\le1$; at $d=\frac12$ the slope jumps up from $-\frac34$ to $-\frac12$.
- For $s<\bar s$, comparative statics of the price from the first-order condition follow from monotonicity of $\hat x$ in $s$ and of the inverse hazard rate.
- When $\mu\to 0$, $\bar s$ falls below the fixed $s$ and matches carry no information, nobody searches beyond the first firm, and the Diamond argument drives price to the monopoly level.

## Sources

- Simon P. Anderson and Regis Renault, Pricing, product diversity, and search costs: a Bertrand-Chamberlin-Diamond model, RAND Journal of Economics 30(4) (1999), 719-735: [doi:10.2307/2556072](https://doi.org/10.2307/2556072)
