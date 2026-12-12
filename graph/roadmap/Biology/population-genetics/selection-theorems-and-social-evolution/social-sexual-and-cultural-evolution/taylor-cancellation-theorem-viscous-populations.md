# Taylor's cancellation theorem for viscous populations

This node covers P. D. Taylor's cancellation theorem (1992) for the evolution of altruism in spatially viscous, homogeneous populations. Consider an infinite island-model or vertex-transitive graph population of haploid individuals with inelastic local density regulation: adults produce offspring in proportion to fecundity, a fraction $d \in (0, 1]$ of offspring disperse globally while $1 - d$ remain in their natal patch, and exactly $N$ juveniles survive per patch to replace the adults. An altruistic actor pays fecundity cost $c$ to confer fecundity benefit $b$ on patch-mates (who share relatedness $R(d)$ with the actor). Taylor proved that although lowering dispersal $d$ increases genetic relatedness $R(d)$, it simultaneously increases local competition among relatives by an amount that cancels the relatedness gain identically: under weak selection, altruism is favored if and only if

$$
\Delta W_{\text{inclusive}} = -c + b\, R(d) - (1 - d)^2 (b - c)\, R(d) = -c + \frac{b - c}{N}
$$

(when the actor's benefit is distributed across all $N$ patch-mates including itself; excluding self gives $-c > 0$), completely independent of the dispersal rate $d \in (0, 1]$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of Taylor's viscous island model (and homogeneous lattice version) with dispersal probability $d$, patch size $N$, and weak additive fecundity effects $(-c, b)$.
2. Exact derivation of the equilibrium identity-by-descent relatedness $R(d)$ between patch-mates as a function of $d$ and $N$.
3. Inclusive-fitness / direct-fitness calculation showing exact algebraic cancellation of $d$ between the kin-benefit term $b R(d)$ and the local-competition displacement term $(1-d)^2 (b - c) R(d)$.

## Sources

- P. D. Taylor, "Altruism in viscous populations—an inclusive fitness model", *Evolutionary Ecology* 6 (1992), 352–356.
- P. D. Taylor, "Inclusive fitness in a homogeneous environment", *Proceedings of the Royal Society of London B* 249 (1992), 299–302.
