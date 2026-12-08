# Credible strategy-proof optimal protocols are winner-pooling under interleaving

In the [discrete-type auction model](../credible-ascending-auctions/ascending-auction-protocols-with-discrete-types.md) with regular and [interleaved](interleaved-type-distributions.md) distributions, a pruned protocol that is optimal, strategy-proof and [credible](../credible-static-auctions/credible-protocols.md) is winner-pooling: at every information set $I_i$ of a bidder $i$ and every history $h \in I_i$, either all types in $W^h_i$, the types of $i$ that might reach $h$ and then win, take the same action at $I_i$, or $W^h_i \cap L^h_i = \emptyset$, where $L^h_i$ is the set of types of $i$ that might reach $h$ and then lose, in the sense of [type sets consistent with past play](../credible-ascending-auctions/type-sets-consistent-with-past-play.md). Pruning is the source's standing assumption from Section 2.2 on (after its Proposition 1).

## Depends on

- [Interleaved type distributions](interleaved-type-distributions.md)
- [Type sets consistent with past play](../credible-ascending-auctions/type-sets-consistent-with-past-play.md)
- [Ascending auction protocols with discrete types](../credible-ascending-auctions/ascending-auction-protocols-with-discrete-types.md)
- [Pruned protocols](../credible-static-auctions/pruned-protocols.md)
- [Credible protocols](../credible-static-auctions/credible-protocols.md)

## Proof depends on

- [Credible strategy-proof optimal protocols are winner-pooling](../credible-ascending-auctions/credible-strategy-proof-optimal-protocols-are-winner-pooling.md)
- [Optimal auctions with finite value sets](../credible-ascending-auctions/optimal-auctions-with-finite-value-sets.md)

## Expansion

The source adapts the safe-deviation algorithm of the symmetric case. A good expansion

(1) uses the virtual-value form of the optimal allocation to describe the winning sets at the first history where winner-pooling fails;

(2) defines the nemesis

$$
\psi(i) = \arg\max_{j \neq i}\{\eta_j(\theta^{K_j}_j) : W^{h^*}_j \neq \emptyset\}
$$

and the types of $\psi(i)$ that $i$-separate at a level $\gamma$,

$$
\{\theta_i : \eta_i(\theta_i) \ge \gamma\} = \{\theta_i : \eta_i(\theta_i) \ge \eta_{\psi(i)}(\theta_{\psi(i)})\}
$$

, whose existence is where interleaving is used;

(3) reruns the three-stage simulation with the threshold

$$
\beta = \min\{\eta_{i^*}(\theta^*_{i^*}), \eta_{\psi(i^*)}(\theta^{K_{\psi(i^*)}}_{\psi(i^*)})\}
$$

, choosing cousins as in the symmetric case; and

(4) proves the deviation is safe and profitable. An optimal strategy-proof protocol induces a revenue-maximizing DSIC auction, so by [optimal auctions with finite value sets](../credible-ascending-auctions/optimal-auctions-with-finite-value-sets.md) a bidder wins only with a largest nonnegative virtual value, which under interleaving is the unique positive maximum.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Appendix B.6.2, Proposition 13 and its proof (pp. 462–464).
