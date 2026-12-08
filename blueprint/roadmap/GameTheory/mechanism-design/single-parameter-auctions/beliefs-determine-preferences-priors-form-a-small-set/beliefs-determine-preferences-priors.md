# Beliefs-determine-preferences priors

Let $\Theta$ be a [private-values type space](private-values-type-spaces-and-common-priors.md) and $p$ a prior on $\Theta$. Then $p$ satisfies the *beliefs-determine-preferences* property for bidder $i$, and is a *BDP prior for bidder $i$*, if there is a measurable set $\Theta^p_i \subseteq \Theta_i$ with $p|_{\Theta_i}(\Theta^p_i) = 1$ such that no two distinct types in $\Theta^p_i$ hold the same beliefs: $\hat b_i(\theta_i) \neq \hat b_i(\theta'_i)$ for all distinct $\theta_i, \theta'_i \in \Theta^p_i$. Since distinct types differ in belief or in preference type, on $\Theta^p_i$ a type's belief determines its valuation. A prior that is BDP for every bidder is a *BDP prior*; a prior that is not BDP for bidder $i$ is an *NBDP prior* for bidder $i$. BDP is a property of a prior, not of a type or a state.

## Depends on

- [Private-values type spaces and common priors](private-values-type-spaces-and-common-priors.md)

## Proof depends on

None.

## Sources

- Aviad Heifetz and Zvika Neeman, "On the Generic (Im)Possibility of Full Surplus Extraction in Mechanism Design", Econometrica 74(1) (2006), 213–233, doi:10.1111/j.1468-0262.2006.00654.x, Section 2.3, Definition 1 (p. 216).
