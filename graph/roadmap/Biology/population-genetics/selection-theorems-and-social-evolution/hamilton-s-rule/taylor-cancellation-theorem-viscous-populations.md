# Taylor's cancellation theorem for viscous populations

This node covers P. D. Taylor's cancellation theorem (1992) for the evolution of altruism in a spatially viscous population. In the haploid infinite-island model each patch holds $N$ adults; adults produce offspring in proportion to their fecundity; each offspring disperses to a random patch with probability $d \in (0, 1]$ and stays on its natal patch with probability $1 - d$; and on every patch exactly $N$ of the offspring present, natives and immigrants alike, survive at random to adulthood (inelastic local density regulation). An actor pays fecundity cost $c$ per unit of altruism and confers total fecundity benefit $b$ on patch members. Let $R(d)$ be the equilibrium probability that two distinct adults on the same patch are identical by descent. It solves $R(d) = (1 - d)^2 \bigl(1/N + (1 - 1/N) R(d)\bigr)$, so

$$
R(d) = \frac{(1 - d)^2}{N - (N - 1)(1 - d)^2}, \qquad 0 \le R(d) < 1,
$$

and $\bar R(d) = 1/N + (1 - 1/N) R(d)$ is the relatedness of an actor to a random member of its patch, itself included. Under weak selection the inclusive-fitness effect of altruism is, up to the positive factor $1/(1 + (b - c)\bar x)$ with $\bar x$ the resident altruism level, the sum of the actor's effect on its own fecundity, its effect on patch-mates weighted by $R(d)$, and the local-competition term $-(1 - d)^2 (b - c)\, \bar R(d)$: the patch's extra output $b - c$ stays with probability $1 - d$ and displaces offspring of the actor's patch, which compete there with probability $1 - d$. Altruism is favoured if and only if this effect is positive, and in both conventions it reduces to an expression in which $d$ enters only through the positive factor $1 - R(d)$:

1. Benefit shared by the $N - 1$ patch-mates, self excluded:

    $$
    -c + b\, R(d) - (1 - d)^2 (b - c)\, \bar R(d) = -c\,\bigl(1 - R(d)\bigr) > 0 \iff c < 0.
    $$

2. Benefit shared by all $N$ patch members, the actor included:

    $$
    \Bigl(\frac{b}{N} - c\Bigr) + \frac{N - 1}{N}\, b\, R(d) - (1 - d)^2 (b - c)\, \bar R(d) = \Bigl(\frac{b}{N} - c\Bigr)\bigl(1 - R(d)\bigr) > 0 \iff \frac{b}{N} > c.
    $$

Both identities follow from $(1 - d)^2 \bar R(d) = R(d)$. So lowering dispersal raises relatedness $R(d)$, but the extra local competition among relatives cancels the gain exactly, and the criterion does not depend on $d \in (0, 1]$. Taylor's companion paper ("Inclusive fitness in a homogeneous environment", 1992) states the cancellation for asexual populations in any homogeneous inelastic environment, such as a stepping-stone model: under weak selection, the competitive effects of the extra offspring cancel every direct effect of the actor except its effect on itself.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of Taylor's viscous island model with dispersal probability $d$, patch size $N$, inelastic local density regulation and weak additive fecundity effects $(-c, b)$, in both conventions for the benefit.
2. Exact derivation of the equilibrium identity-by-descent relatedness $R(d)$ between distinct patch-mates and of $\bar R(d) = 1/N + (1 - 1/N) R(d)$.
3. Direct-fitness calculation of the inclusive-fitness effect, $\partial w/\partial x + R(d)\, \partial w/\partial y + \bar R(d)\, \partial w/\partial z$ for the actor's, patch-mates' and patch's altruism levels $x, y, z$, and its reduction to $-c(1 - R(d))$ (self excluded) or $(b/N - c)(1 - R(d))$ (self included) through $(1 - d)^2 \bar R(d) = R(d)$.

## Sources

- P. D. Taylor, "Altruism in viscous populations—an inclusive fitness model", *Evolutionary Ecology* 6 (1992), 352–356.
- P. D. Taylor, "Inclusive fitness in a homogeneous environment", *Proceedings of the Royal Society of London B* 249 (1992), 299–302 (abstract: cancellation of all direct effects except the actor's effect on itself, for asexual populations in a homogeneous inelastic environment under weak selection).
- P. D. Taylor and S. A. Frank, "How to make a kin selection model", *Journal of Theoretical Biology* 180 (1996), 27–37 (direct-fitness method).
