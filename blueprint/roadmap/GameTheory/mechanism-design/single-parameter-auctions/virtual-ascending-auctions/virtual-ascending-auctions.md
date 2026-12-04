# Virtual ascending auctions

In the [discrete-type auction model](../credible-ascending-auctions/ascending-auction-protocols-with-discrete-types.md), a protocol is a *virtual ascending auction* if its allocation rule gives the object to a bidder with the highest virtual value when that value is positive, and to nobody otherwise,

$$\tilde y(\theta_N) \in \begin{cases} \arg\max_i \eta_i(\theta_i) & \text{if } \max_i \eta_i(\theta_i) > 0, \\ \{0\} & \text{otherwise,} \end{cases}$$

and it satisfies every other clause of an ascending auction: threshold pricing, initial bids $\theta^1_i$, offered prices with accepting and quitting actions, and a winner paying his current bid. Bids are thus scored by their virtual values: a bidder may have to bid more to beat a lower bid of another bidder.

## Depends on

- [Ascending auction protocols with discrete types](../credible-ascending-auctions/ascending-auction-protocols-with-discrete-types.md)

## Proof depends on

None.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 3.2, Definition 17 and the paragraph after Theorem 6 (pp. 444–445).
