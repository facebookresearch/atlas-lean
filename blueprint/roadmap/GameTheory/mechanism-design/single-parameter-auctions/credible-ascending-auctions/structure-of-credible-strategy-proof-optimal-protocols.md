# Structure of credible strategy-proof optimal protocols

If the distributions of [discrete types](ascending-auction-protocols-with-discrete-types.md) are symmetric and regular, each bidder has at least two values ($K_i \ge 2$), so that $\eta_i(\theta^1_i) < 0$, and a pruned protocol is optimal, orderly, concise, credible and strategy-proof, then for every non-terminal history $h$ and bidder $i$ (in the notation of [type sets consistent with past play](type-sets-consistent-with-past-play.md)):

(1) if $W^h_i \neq \varnothing$, then

$$
\Theta^h_i \supseteq \{\theta_i : \tilde y(\theta_i, \underline\theta^h_{-i}) = i\}
$$

, where $\underline\theta^h_{-i}$ is the profile of least consistent types;

(2) for all $\theta_i, \theta_i' \in L^h_i \setminus W^h_i$ and $\theta_{-i} \in \Theta^h_{-i}$, $\tilde y(\theta_i, \theta_{-i}) = \tilde y(\theta_i', \theta_{-i})$;

and if the player $i$ to move at $h$ has $W^h_i \cap L^h_i = \varnothing$ and $W^h_i \neq \varnothing$, then $i$ faces a posted price at $h$. Pruning is the source's standing assumption from Section 2.2 on (after its Proposition 1); $K_i \ge 2$ is stated here explicitly, and the source's argument uses it.

## Proof sketch

Induct on the number of predecessors of $h$; at the initial history every $\Theta^h_i = \Theta_i$ and the claims follow from orderliness. For a successor $h'$ of $h$ there are four cases. (1) If $W^h_i = \varnothing$, then $W^{h'}_i = \varnothing$ and $L^{h'}_i \setminus W^{h'}_i \subseteq L^h_i \setminus W^h_i$, so both parts carry over. (2) If $i$ is not to move and $W^h_i \neq \varnothing$, then $\Theta^{h'}_i = \Theta^h_i$ and, by orderliness, the set in part 1 can only shrink as the others' consistent types rise; if $W^{h'}_i$ is smaller than $W^h_i$, every type in $L^{h'}_i \setminus W^{h'}_i$ is below the mover's least consistent type, and orderliness gives part 2. (3) If $i$ is to move and $W^h_i \cap L^h_i \neq \varnothing$, winner-pooling gives an action $a^*$ taken by all of $W^h_i$; after $a^*$ part 1 holds because $W^h_i$ is exactly the set in part 1 and the others' sets do not change, and after any other action $W^{h'}_i = \varnothing$. (4) If $i$ is to move with $W^h_i \cap L^h_i = \varnothing$ and $W^h_i \neq \varnothing$, let $\theta_i'$ be the least type winning against $\underline\theta^h_{-i}$; it never loses from $h$, so by orderliness the threshold equals $\theta_i'$ against every consistent $\theta_{-i}$, and by threshold pricing $i$ faces the posted price $\theta_i'$; by conciseness $i$ does not move again, each successor has $L^{h'}_i = \varnothing$ (then, by pruning, $h'$ is terminal) or $W^{h'}_i = \varnothing$, and part 2 carries over. Case 4 is also the final claim.

## Depends on

- [Ascending auction protocols with discrete types](ascending-auction-protocols-with-discrete-types.md)
- [Type sets consistent with past play](type-sets-consistent-with-past-play.md)
- [Pruned protocols](../credible-static-auctions/pruned-protocols.md)

## Proof depends on

- [Credible strategy-proof optimal protocols are winner-pooling](credible-strategy-proof-optimal-protocols-are-winner-pooling.md)
- [Optimal strategy-proof protocols have threshold pricing](optimal-strategy-proof-protocols-have-threshold-pricing.md)

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Appendix B.5.2, Proposition 12 and its proof (pp. 460–461).
