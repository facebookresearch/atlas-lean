# Ascending auctions are strategy-proof

Every pruned [ascending auction](ascending-auction-protocols-with-discrete-types.md) is strategy-proof: for every bidder $i$, every type $\theta_i$, every interim strategy $\sigma_i$, every strategy profile $S'_{-i}$ and every $\theta_{-i}$, $u_i(S_i(\theta_i), S'_{-i}(\theta_{-i}), \theta_i)$ $\ge u_i(\sigma_i, S'_{-i}(\theta_{-i}), \theta_i)$.

## Proof sketch

If the two paths of play coincide there is nothing to show; otherwise consider the first history $h$ at which $S_i(\theta_i)$ and $\sigma_i$ act differently. (1) If $\sigma_i$ quits, it yields $0$; since the protocol is pruned there is $\theta'_{-i}$ for which the truthful path against $S_{-i}(\theta'_{-i})$ is the same as against $S'_{-i}(\theta_{-i})$, and by orderliness and threshold pricing the truthful payoff there is at least $0$. (2) If $\sigma_i$ accepts while $S_i(\theta_i)$ quits, the truthful payoff is $0$; by pruning the deviation's outcome is the outcome of some truthful profile $(\theta'_i, \theta'_{-i})$, and since $\theta_i$ quits at $h$ orderliness gives $\tilde y(\theta_i, \theta'_{-i}) \neq i$, so either $i$ does not win there, or he wins at a threshold price above $\theta_i$; either way the deviation's payoff is at most $0$. (3) If both accept with different actions, the information set is of the second kind in the definition, so both end with a win at the same price.

## Depends on

- [Ascending auction protocols with discrete types](ascending-auction-protocols-with-discrete-types.md)

## Proof depends on

None.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Appendix B.5.1, Lemma 2 and its proof (p. 454); the source works with pruned protocols, which its Proposition 1 shows is without loss for Bayes incentive-compatible protocols.
