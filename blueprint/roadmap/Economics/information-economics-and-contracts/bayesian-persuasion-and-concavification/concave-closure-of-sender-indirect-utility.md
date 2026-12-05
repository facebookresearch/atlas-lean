# Concave closure (concavification) of sender indirect utility

The concave closure (concavification) $\operatorname{cav}(\hat{v})$ of a bounded function $\hat{v}$ on the belief simplex $\Delta(\Omega)$ is the pointwise smallest concave function everywhere dominating $\hat{v}$, equivalently the upper boundary of the convex hull of its hypograph.

Let $\Omega$ be a finite nonempty state space and let $\hat{v} : \Delta(\Omega) \to \mathbb{R}$ be the bounded upper-semicontinuous sender indirect utility of a [Bayesian persuasion problem](bayesian-persuasion-problem.md).

The **concave closure** (or **concavification**) $\operatorname{cav}(\hat{v}) : \Delta(\Omega) \to \mathbb{R}$ is defined for every $\mu \in \Delta(\Omega)$ by

$$
\operatorname{cav}(\hat{v})(\mu) = \sup \bigl\{ z \in \mathbb{R} : (\mu, z) \in \operatorname{co}\bigl(\operatorname{hyp}(\hat{v})\bigr) \bigr\},
$$

where $\operatorname{co}(\cdot)$ denotes the convex hull and the hypograph of $\hat{v}$ is

$$
\operatorname{hyp}(\hat{v}) = \bigl\{(\nu, z) \in \Delta(\Omega) \times \mathbb{R} : z \le \hat{v}(\nu)\bigr\}.
$$

Equivalently,

$$
\operatorname{cav}(\hat{v})(\mu) = \inf \bigl\{ g(\mu) : g : \Delta(\Omega) \to \mathbb{R} \text{ is concave and } g \ge \hat{v} \text{ on } \Delta(\Omega) \bigr\},
$$

and $\operatorname{cav}(\hat{v})$ is itself concave and bounded on $\Delta(\Omega)$.

## Depends on

- [Finite-state Bayesian persuasion problem](bayesian-persuasion-problem.md)

## Proof depends on

None.

## Sources

- Emir Kamenica and Matthew Gentzkow, "Bayesian Persuasion", *American Economic Review* 101(6):2590–2615, 2011, [doi:10.1257/aer.101.6.2590](https://doi.org/10.1257/aer.101.6.2590), Section I.B ($\hat{v}$ on p. 2595; $V(\mu)$ on p. 2596).
