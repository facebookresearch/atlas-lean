# Ascending auction protocols with discrete types

In the auction setting of the [credible-protocol framework](../credible-static-auctions/credible-protocols.md), as for [static auction protocols](../credible-static-auctions/static-auction-protocols-in-the-private-values-model.md) but with discrete types, bidder $i$'s values form a finite set $\Theta_i = \{\theta^1_i, \dots, \theta^{K_i}_i\}$ with $\theta^1_i = 0$ and $\theta^{k+1}_i > \theta^k_i$, drawn independently with probability mass function $f_i : \Theta_i \to (0, 1]$ and distribution function $F_i(\theta^k_i) = \sum_{l \le k} f_i(\theta^l_i)$; the distributions are *symmetric* if all $\Theta_i$ and all $F_i$ coincide. The *virtual value* of $\theta^k_i$ is

$$\eta_i(\theta^k_i) = \theta^k_i - \frac{1 - F_i(\theta^k_i)}{f_i(\theta^k_i)}\big(\theta^{k+1}_i - \theta^k_i\big) \tag{1}$$

($\theta^{K_i+1}_i$ arbitrary), and the distributions are *regular* if every $\eta_i$ is strictly increasing. A protocol $(G, S_N)$ induces an allocation rule $\tilde y$ and payments $\tilde t_i$; it is *optimal* if it maximizes expected revenue among Bayes incentive-compatible protocols with *voluntary participation* (each bidder has an interim strategy that guarantees he does not win and pays nothing, whatever the others do). It is *strategy-proof* if for every bidder $i$, every strategy profile $S'_{-i}$ of the others and every type $\theta_i$, $S_i(\theta_i)$ maximizes

$$
\mathbb{E}_{\theta_{-i}}[u_i(\sigma_i, S'_{-i}(\theta_{-i}), \theta_i)]
$$

over interim strategies $\sigma_i$. It is *pruned* if every history lies on the path of play of some type profile, every non-terminal history has at least two successors, and at every non-terminal history where $i$ plays there are $\theta_i, \theta_i', \theta_{-i}$ whose paths both pass through it and lead to different outcomes.

With a reserve price $\rho$, the protocol is *orderly* if there is a strict total order $\triangleright$ on $\{\rho\} \cup \bigcup_i \Theta_i$ such that $i$ wins exactly when $\theta_i \triangleright \rho$ and $\theta_i \triangleright \theta_j$ for all $j \neq i$; $\theta_i \triangleright \theta_j$ whenever $\theta_i > \theta_j$; $\theta_i \triangleright \rho$ exactly when $\theta_i \ge \rho$; and ties between equal values are broken consistently across values. It has *threshold pricing* if a winner pays $\min\{\theta_i' \in \Theta_i : \tilde y(\theta_i', \theta_{-i}) = i\}$ and a loser pays $0$. It is an *ascending auction* if it is orderly, has threshold pricing, all bidders start with bids $\theta^1_i$, and at each non-terminal history some bidder $i$ is offered a price in $\Theta_i$ no lower than his current bid and each available action either accepts it (raising his bid to it) or quits (after which he is not called again, does not win and pays $0$); he knows the price and which actions accept; at each information set either exactly one action accepts, or every accepting action ends his play with a win at the offered price; and a winner pays his current bid. Bidder $i$ *faces a posted price* at $h$ if he plays at $h$ and there is a price $\tau_h$ that he pays at every later terminal history at which he wins; the protocol is *concise* if whenever $i$ faces a posted price at $h$, the information set of $h$ is a singleton and $i$ does not play after $h$.

## Depends on

- [Credible protocols](../credible-static-auctions/credible-protocols.md)
- [Static auction protocols in the private values model](../credible-static-auctions/static-auction-protocols-in-the-private-values-model.md)

## Proof depends on

None.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 2, Definitions 2 and 5; Section 3.1, Definition 11; Section 3.2, the discrete model, Definitions 12–15 and the discussion of concise protocols (pp. 431–443).
