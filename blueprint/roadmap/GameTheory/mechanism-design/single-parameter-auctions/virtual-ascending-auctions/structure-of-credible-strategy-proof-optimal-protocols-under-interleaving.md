# Structure of credible strategy-proof optimal protocols under interleaving

In the [discrete-type auction model](../credible-ascending-auctions/ascending-auction-protocols-with-discrete-types.md) with regular and [interleaved](interleaved-type-distributions.md) distributions, let a pruned protocol be optimal, credible and strategy-proof, and use the winning sets $W^h_i$, losing sets $L^h_i$ and type sets $\Theta^h_i$ of [type sets consistent with past play](../credible-ascending-auctions/type-sets-consistent-with-past-play.md). For every non-terminal history $h$ and every bidder $i$:

1. if $W^h_i \neq \emptyset$, then $\Theta^h_i$ $\supseteq \{\theta_i : \tilde y(\theta_i, \theta^h_{-i}) = i\}$;
2. for all $\theta_i, \theta'_i \in L^h_i \setminus W^h_i$ and all $\theta_{-i} \in \Theta^h_{-i}$, $\tilde y(\theta_i, \theta_{-i}) = \tilde y(\theta'_i, \theta_{-i})$.

Moreover, if the bidder $P(h)$ to play at $h$ has $W^h_{P(h)} \cap L^h_{P(h)} = \emptyset$ and $W^h_{P(h)} \neq \emptyset$, then $P(h)$ faces a posted price at $h$. Pruning is the source's standing assumption from Section 2.2 on (after its Proposition 1).

## Depends on

- [Interleaved type distributions](interleaved-type-distributions.md)
- [Type sets consistent with past play](../credible-ascending-auctions/type-sets-consistent-with-past-play.md)
- [Ascending auction protocols with discrete types](../credible-ascending-auctions/ascending-auction-protocols-with-discrete-types.md)
- [Pruned protocols](../credible-static-auctions/pruned-protocols.md)
- [Credible protocols](../credible-static-auctions/credible-protocols.md)

## Proof depends on

- [Credible strategy-proof optimal protocols are winner-pooling under interleaving](credible-strategy-proof-optimal-protocols-are-winner-pooling-under-interleaving.md)
- [Structure of credible strategy-proof optimal protocols](../credible-ascending-auctions/structure-of-credible-strategy-proof-optimal-protocols.md)
- [Optimal auctions with finite value sets](../credible-ascending-auctions/optimal-auctions-with-finite-value-sets.md)

## Expansion

The source says the proof parallels that of the symmetric structure result, invoking winner-pooling under interleaving instead of winner-pooling and the virtual-value form of the allocation instead of orderliness. The symmetric proof uses orderliness at four places, and four facts about an allocation that gives the object to the bidder of largest positive virtual value, under regular and interleaved distributions with a fixed tie-breaking rule, replace them: (a) for fixed $\theta_{-i}$ the types of $i$ that win form an upper set, since $\eta_i$ is increasing; (b) this set shrinks as the other bidders' types rise, since their virtual values rise; (c) no two bidders have equal virtual values and no virtual value is $0$, so the winner is unique; and (d) if a type set of $i$ contains no type that wins against any consistent $\theta_{-i}$, the winner does not depend on which of those types $i$ has. Fact (d) replaces orderliness in the base case; facts (a) and (b) replace it in the case of a bidder not called to play, both for the containment of the winning set and for the step placing the losing types below the least consistent type of the bidder who moves; fact (a) gives the first equality in the case of a bidder who moves while some type both can win and can lose; and facts (a)–(c) give that the least winning type against every consistent profile is at least the least winning type against the least consistent profile, in the case of a posted price. The type-set lemma and threshold pricing enter as in the symmetric proof. An optimal strategy-proof protocol induces a revenue-maximizing DSIC auction, so by [optimal auctions with finite value sets](../credible-ascending-auctions/optimal-auctions-with-finite-value-sets.md) a bidder wins only with a largest nonnegative virtual value, which under interleaving is the unique positive maximum.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Appendix B.6.2, Proposition 14 and its proof (p. 464).
