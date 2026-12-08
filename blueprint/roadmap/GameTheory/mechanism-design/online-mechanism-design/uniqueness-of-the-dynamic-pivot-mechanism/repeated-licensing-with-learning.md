# Repeated licensing with learning

In *repeated licensing with learning*, a single object is allocated in every period to one of the bidders $i \in \{1, \dots, I\}$ in the model of [dynamic direct mechanisms](dynamic-direct-mechanisms-and-marginal-contributions.md). Bidder $i$'s true value $\omega_i \in [0, 1]$ is unknown; its state $\theta_{it}$ is its posterior on $\omega_i$, independent across bidders, and only the period's winner observes new information and updates by Bayes' rule. The efficient policy is the index policy of the multi-armed bandit problem: allocate to a bidder with the highest index

$$
\gamma_i(h_{it}) = \max_{\tau_i} \mathbb E \Big[ \sum_{l=0}^{\tau_i} \delta^l v_i(a_{t+l}) \Big] \Big/ \mathbb E \Big[ \sum_{l=0}^{\tau_i} \delta^l \Big],
$$

where the maximum is over stopping times and $a_{t+l}$ allocates to $i$ in each of the $l$ periods.

## Depends on

- [Dynamic direct mechanisms and marginal contributions](dynamic-direct-mechanisms-and-marginal-contributions.md)

## Proof depends on

None.

## Sources

- Dirk Bergemann and Juuso Välimäki, "The Dynamic Pivot Mechanism", Econometrica 78(2) (2010), 771–789, doi:10.3982/ECTA7260, Section 5 (pp. 786–787).
