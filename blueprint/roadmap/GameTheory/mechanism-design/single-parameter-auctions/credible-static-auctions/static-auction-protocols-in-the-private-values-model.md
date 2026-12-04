# Static auction protocols in the private values model

In the auction setting of the credible-protocol framework there are at least two bidders; an outcome $(y, t_N)$ names a winner $y \in N \cup \{0\}$ (with $0$ meaning no sale) and payments $t_N \in \mathbb{R}^{N}$; bidder $i$ has private value $\theta_i \in \Theta_i = [0,1]$, drawn independently with a continuous full-support density $f_i$, and utility $\mathbf{1}_{i = y}\,\theta_i - t_i$; each bidder observes whether he wins and his own payment; the auctioneer's utility is revenue $\sum_i t_i$. A protocol induces an allocation rule $\tilde y(\theta_N)$ and payments $\tilde t_i(\theta_N)$, assumed jointly measurable and measurable in each argument separately. Each payment $\tilde t_i$ is also assumed integrable over $\Theta_N$, and integrable over $\Theta_i$ in its first argument for each fixed $\theta_{-i}$, so that the expected payments used below are finite, assumed here. A protocol is *optimal* if it maximizes expected revenue among BIC protocols in which every bidder has a strategy that guarantees he does not win and pays nothing whatever the others do. It is *static* if each bidder has exactly one information set and is called to play on the way to every terminal history; *winner-paying* if $\tilde t_i(\theta_N) \neq 0$ implies $\tilde y(\theta_N) = i$; *contestable* if almost everywhere, whenever $i$ wins at $(\theta_i, \theta_{-i})$ there is $\theta'_{-i}$ at which he does not.

A static protocol is a *first-price auction* if each bidder either declines or places a bid from a set $B_i \subseteq \mathbb{R}_{\ge 0}$, a bidder pays his bid if he wins and $0$ otherwise, and if anyone bids then some highest bidder wins, else nobody wins. It is a *twin-bid auction* if each bidder places a bid $(b^W_i, b^L_i)$ from a set $B_i \subseteq \mathbb{R}^2$, pays $b^W_i$ if he wins and $b^L_i$ if he loses, someone wins whenever some bid has $b^W_i - b^L_i > 0$, and a winner has $b^W_i - b^L_i \ge \max\{0, \max_{j \neq i}(b^W_j - b^L_j)\}$. Either property holds *almost everywhere* if its clauses hold for almost every type profile.

## Depends on

- [Credible protocols](credible-protocols.md)

## Proof depends on

None.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 3 and 3.1 (outcomes, observation partitions, Definition 5, measurability conditions, Definitions 6–10).
