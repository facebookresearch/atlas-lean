# Strategy-proof protocols have monotone allocation rules

If a protocol in the auction setting with [discrete types](ascending-auction-protocols-with-discrete-types.md) is strategy-proof, then its allocation rule is monotone: if $\theta_i < \theta_i'$ and $\tilde y(\theta_i, \theta_{-i}) = i$, then $\tilde y(\theta_i', \theta_{-i}) = i$.

## Proof sketch

Suppose $\tilde y(\theta_i', \theta_{-i}) \neq i$. Strategy-proofness for $\theta_i'$ against imitating $\theta_i$ (with the others playing as $\theta_{-i}$) gives $-\tilde t_i(\theta_i', \theta_{-i})$ $\ge \theta_i' - \tilde t_i(\theta_i, \theta_{-i})$ $> \theta_i - \tilde t_i(\theta_i, \theta_{-i})$, so $\theta_i$ would gain by imitating $\theta_i'$, contradicting strategy-proofness.

## Depends on

- [Ascending auction protocols with discrete types](ascending-auction-protocols-with-discrete-types.md)

## Proof depends on

None.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Appendix B.5.2, Proposition 7 and its proof (p. 455).
