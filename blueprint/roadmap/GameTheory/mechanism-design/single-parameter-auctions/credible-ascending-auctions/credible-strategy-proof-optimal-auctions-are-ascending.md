# Credible strategy-proof optimal auctions are ascending

If the distributions of [discrete types](ascending-auction-protocols-with-discrete-types.md) are regular and symmetric, each bidder has at least two values ($K_i \ge 2$), so that $\eta_i(\theta^1_i) < 0$, and a pruned protocol is optimal, concise, orderly, credible and strategy-proof, then it is an ascending auction. Pruning is the source's standing assumption from Section 2.2 on (after its Proposition 1); $K_i \ge 2$ is stated here explicitly, and the source's argument uses it.

## Proof sketch

Orderliness is assumed and threshold pricing holds by the threshold-pricing result. Label prices and actions at each non-terminal history $h$ with mover $i$ and information set $I_i$. (1) $W^h_i = \varnothing$ cannot occur: then $i$'s type no longer affects the outcome by the structure result and threshold pricing, contradicting pruning. (2) If $W^h_i \cap L^h_i \neq \varnothing$, winner-pooling gives an action $a^*$ taken by all of $W^h_i$; it is the unique accepting action, every other action quits, and the offered price is $\min\{\theta_i \in \Theta^h_i : S_i(I_i, \theta_i) = a^*\}$, which is at least the current bid because consistent type sets shrink. After any other action $W_i = \varnothing$, so $i$ loses, pays $0$ and is not called again; the highest type is in $W^h_i$, so $i$ knows which action accepts and the price. (3) If $W^h_i \neq \varnothing = W^h_i \cap L^h_i$, $i$ faces a posted price $\tau_h$ by the structure result; by conciseness $I_i$ is a singleton and $i$ does not move again, so his earlier moves were of kind (2) and $\tau_h$ is at least his current bid; each action is taken only by winning or only by losing types, the former accept (winning at $\tau_h$) and the latter quit. Finally, if $i$ wins at a terminal history $z$ whose last move of $i$ was of kind (2) at $h$, the structure result and threshold pricing give $\min\{\theta_i \in \Theta^h_i : S_i(I_i, \theta_i) = a^*\}$ $= \min\{\theta_i : \tilde y(\theta_i, \theta^z_{-i}) = i\}$, so $i$ pays his current bid.

## Depends on

- [Ascending auction protocols with discrete types](ascending-auction-protocols-with-discrete-types.md)
- [Credible protocols](../credible-static-auctions/credible-protocols.md)

## Proof depends on

- [Optimal strategy-proof protocols have threshold pricing](optimal-strategy-proof-protocols-have-threshold-pricing.md)
- [Credible strategy-proof optimal protocols are winner-pooling](credible-strategy-proof-optimal-protocols-are-winner-pooling.md)
- [Structure of credible strategy-proof optimal protocols](structure-of-credible-strategy-proof-optimal-protocols.md)
- [Type sets consistent with past play](type-sets-consistent-with-past-play.md)

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 3.2, Theorem 4, second claim (p. 443); Appendix B.5.2, the concluding construction after Proposition 12 (pp. 461–462).
